import Lax238815Proofs.TimeBridge.Straight

/-!
# A general instruction count from a space bound

A deterministic program that terminates never repeats a configuration. Hence an execution
under the bound `bound` executes fewer instructions than there are configurations with
stacks below `bound`: at most `|State| * (n + 2) * ((|Γ| + 1) ^ bound) ^ |K|`, where `State`
is the set of states of the compiled block, `n` the length of the input, `Γ` the stack
alphabet and `K` the set of stacks. This turns every execution of the library in small
space into an execution with an instruction count.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs Lax434930Proofs.SavitchProofs.MachinePaths
open Lax434930Proofs.SavitchProofs.StackLanguage
open scoped Classical

noncomputable section

section Paths

variable {α : Type} {R : α → α → Prop}

/-- For a deterministic relation, all paths from a point to a point without successors have
the same length. -/
lemma path_length_unique (hdet : ∀ a b c, R a b → R a c → b = c) {z : α}
    (hz : ∀ b, ¬ R z b) {n m : ℕ} {a : α} (hn : Path R n a z) (hm : Path R m a z) :
    n = m := by
  induction hn generalizing m with
  | nil =>
    cases hm with
    | nil => rfl
    | cons he _ => exact (hz _ he).elim
  | cons he _ ih =>
    cases hm with
    | nil => exact (hz _ he).elim
    | cons he' hm' =>
      obtain rfl := hdet _ _ _ he he'
      rw [ih hz hm']

/-- For a deterministic relation, a path of length `n` to a point without successors visits
`n + 1` different points; each of them is the last point or has a successor. -/
lemma path_points (hdet : ∀ a b c, R a b → R a c → b = c) {z : α}
    (hz : ∀ b, ¬ R z b) {n : ℕ} {a : α} (hp : Path R n a z) :
    ∃ s : Finset α, s.card = n + 1 ∧
      ∀ x ∈ s, (x = z ∨ ∃ b, R x b) ∧ ∃ k, k ≤ n ∧ Path R k x z := by
  induction hp with
  | nil a =>
    refine ⟨{a}, by simp, ?_⟩
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨Or.inl rfl, 0, le_rfl, .nil _⟩
  | @cons n a b z he hp ih =>
    obtain ⟨s, hcard, hs⟩ := ih hz
    have ha : a ∉ s := by
      intro hmem
      obtain ⟨_, k, hk, hpath⟩ := hs a hmem
      have := path_length_unique hdet hz hpath (Path.cons he hp)
      omega
    refine ⟨insert a s, by rw [Finset.card_insert_of_notMem ha, hcard], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Or.inr ⟨b, he⟩, n + 1, le_rfl, .cons he hp⟩
    · obtain ⟨h₁, k, hk, hpath⟩ := hs x hx
      exact ⟨h₁, k, by omega, hpath⟩

end Paths

variable {K Γ Q : Type}

/-- The finite description of a configuration with stacks below `bound`: its state, the
position of its input head, and the first `bound` cells of every stack. -/
def configCode (w : Word) (bound : ℕ) (c : StackMachine.Config K Γ Q) :
    Q × Fin (w.length + 2) × (K → Fin bound → Option Γ) :=
  (c.state, ⟨min c.inputHead (w.length + 1), by omega⟩, fun k i => (c.store k)[i.val]?)

/-- Two configurations with stacks below `bound` and the same finite description are
equal. -/
lemma configCode_injOn (w : Word) (bound : ℕ) {c c' : StackMachine.Config K Γ Q}
    (hc : StackMachine.Good w bound c) (hc' : StackMachine.Good w bound c')
    (h : configCode w bound c = configCode w bound c') : c = c' := by
  obtain ⟨q, i, S⟩ := c
  obtain ⟨q', i', S'⟩ := c'
  simp only [configCode, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hq, hi, hS⟩ := h
  have hi₁ : i ≤ w.length + 1 := hc.1
  have hi₂ : i' ≤ w.length + 1 := hc'.1
  have hii : i = i' := by
    rw [Nat.min_eq_left hi₁, Nat.min_eq_left hi₂] at hi
    exact hi
  have hSS : S = S' := by
    funext k
    apply List.ext_getElem?
    intro j
    by_cases hj : j < bound
    · exact congrFun (congrFun hS k) ⟨j, hj⟩
    · have h₁ : (S k).length ≤ j := by have := hc.2 k; simp only at this; omega
      have h₂ : (S' k).length ≤ j := by have := hc'.2 k; simp only at this; omega
      rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]
  subst hq hii hSS
  rfl

variable [Fintype K] [Fintype Γ] [Fintype Q]

/-- A path of `n` instructions of a deterministic stack program to a halted configuration,
with all stacks below `bound`, has `n + 1 ≤ |Q| * (|w| + 2) * ((|Γ| + 1) ^ bound) ^ |K|`. -/
lemma safe_path_card (P : StackMachine.Program K Γ Q) (w : Word) (bound : ℕ) {n : ℕ}
    {c z : StackMachine.Config K Γ Q}
    (hp : Path (StackMachine.SafeStep P w bound) n c z) (hz : P.step w z = none)
    (hg : StackMachine.Good w bound z) :
    n + 1 ≤ Fintype.card Q * (w.length + 2) * ((Fintype.card Γ + 1) ^ bound) ^ Fintype.card K := by
  obtain ⟨s, hcard, hs⟩ := path_points (R := StackMachine.SafeStep P w bound)
    (fun a b c hb hc => Option.some.inj (hb.1.symm.trans hc.1))
    (fun b hb => by have h₁ := hb.1; rw [hz] at h₁; exact absurd h₁ (by simp)) hp
  have hgood : ∀ x ∈ s, StackMachine.Good w bound x := by
    intro x hx
    rcases (hs x hx).1 with rfl | ⟨b, hb⟩
    · exact hg
    · exact hb.2.1
  have hinj : Set.InjOn (configCode w bound) (s : Set (StackMachine.Config K Γ Q)) :=
    fun x hx y hy hxy => configCode_injOn w bound (hgood x hx) (hgood y hy) hxy
  have hle := Finset.card_le_univ (s.image (configCode w bound))
  rw [Finset.card_image_of_injOn hinj, hcard] at hle
  refine hle.trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_option, Nat.mul_assoc]

/-- An execution of a deterministic command under the bound `bound` executes at most
`|State| * (|w| + 2) * ((|Γ| + 1) ^ bound) ^ |K|` instructions, where `State` is the set of
states of the compiled block. -/
theorem execT_of_exec {σ : Type} [Fintype σ] {w : Word} {bound : ℕ} {c : Command K Γ σ}
    {d e : Data K Γ σ} (h : Exec w bound c d e) :
    ExecT w bound c d e (Fintype.card (compile c).State * (w.length + 2) *
      ((Fintype.card Γ + 1) ^ bound) ^ Fintype.card K) := by
  obtain ⟨n, hT, hd, he, q, hq, hp⟩ := exists_exact h
  have hz : ((compile c).program d.state).step w ((compile c).point q e) = none := by
    have hhalt := (compile c).done_halt q e.state hq (readInput w e.inputHead)
    simp [Block.program, StackMachine.Program.step, Block.point, hhalt]
  have hcard := safe_path_card ((compile c).program d.state) w bound hp hz he
  exact hT.weaken (by omega)

end

end Lax238815Proofs.TimeBridge
