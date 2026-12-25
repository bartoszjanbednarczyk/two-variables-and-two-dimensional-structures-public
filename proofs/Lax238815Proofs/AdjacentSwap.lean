import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Sort
import Lax238815.AdjacentSwap

set_option linter.unusedVariables.analyzeTactics true

/-!
# Invariance is invariance under swaps of neighbours

Observation 4.2: a sentence is order-successor-invariant if and only if its truth is preserved
whenever two neighbours of the linear order are swapped. The paper's justification is one
sentence: bubble sort turns any linear order into any other by swaps of neighbours.
Not in the paper: the truth of the sentence is carried from one linear order to any other
along a sequence of such swaps, and, by exchanging the two orders, back; the direction
from left to right is an instance of invariance.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwappedOrder

/-- Not in the paper: the paper's definition of `⪯^{ab}` takes for granted that
`⪯^{ab}` is a linear order whenever `⪯` is one.

Paper uses: none -/
theorem AdjacentSwap.swapped_isLinOrd {A : Type} {le : A → A → Prop} (hle : IsLinOrd le)
    (a b : A) : IsLinOrd (swapped le a b) := by
  classical
  exact ⟨fun c => hle.refl _,
    fun c d h1 h2 => (Equiv.swap a b).injective (hle.antisymm _ _ h1 h2),
    fun c d e h1 h2 => hle.trans _ _ _ h1 h2,
    fun c d => hle.total _ _⟩

/-- A linear order on a finite set is the order of `Fin n` transported along a bijection. -/
theorem AdjacentSwap.exists_equiv_fin {A : Type} [Fintype A] {le : A → A → Prop}
    (hle : IsLinOrd le) {k : ℕ} (hk : Fintype.card A = k) :
    ∃ e : A ≃ Fin k, ∀ x y, le x y ↔ e x ≤ e y := by
  classical
  let _ : LinearOrder A :=
    { le := le
      le_refl := hle.refl
      le_trans := hle.trans
      le_antisymm := hle.antisymm
      le_total := hle.total
      toDecidableLE := Classical.decRel _ }
  let f : Fin k ≃o A := monoEquivOfFin A hk
  exact ⟨f.symm.toEquiv, fun x y => (f.symm.le_iff_le (x := x) (y := y)).symm⟩

/-- Swapping two consecutive positions `i, i + 1` of an enumeration `e` of `A` is one swap of
neighbours of the order that `e` induces. -/
theorem AdjacentSwap.swap_step {A : Type} {n : ℕ} (e : A ≃ Fin (n + 1)) (i : Fin n) :
    ∃ a b, succOf (fun x y : A => e x ≤ e y) a b ∧
      (fun x y : A => Equiv.swap i.castSucc i.succ (e x) ≤ Equiv.swap i.castSucc i.succ (e y))
        = swapped (fun x y : A => e x ≤ e y) a b := by
  classical
  refine ⟨e.symm i.castSucc, e.symm i.succ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Equiv.apply_symm_apply]
    exact Fin.castSucc_le_succ i
  · simp only [Equiv.apply_symm_apply, not_le]
    exact Fin.castSucc_lt_succ
  · rintro ⟨c, ⟨-, h1⟩, ⟨-, h2⟩⟩
    simp only [Equiv.apply_symm_apply, not_le] at h1 h2
    rw [Fin.lt_def] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · funext x y
    have key : ∀ z : A, e (Equiv.swap (e.symm i.castSucc) (e.symm i.succ) z)
        = Equiv.swap i.castSucc i.succ (e z) := by
      intro z
      rw [← e.injective.swap_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    unfold swapped
    rw [← key x, ← key y]

/-- A permutation of the positions is reached by swaps of neighbours: the order induced by
`e` is turned into the order induced by `e` followed by `σ`. -/
theorem AdjacentSwap.perm_chain {A : Type} {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ∀ e : A ≃ Fin (n + 1),
      Relation.ReflTransGen
        (fun l l' : A → A → Prop => ∃ a b, succOf l a b ∧ l' = swapped l a b)
        (fun x y => e x ≤ e y) (fun x y => σ (e x) ≤ σ (e y)) := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    intro e
    exact Relation.ReflTransGen.single (AdjacentSwap.swap_step e i)
  | one => intro e; exact Relation.ReflTransGen.refl
  | mul σ τ _ _ ihσ ihτ =>
    intro e
    exact (ihτ e).trans (ihσ (e.trans τ))

/-- Paper: "Indeed, bubble sort turns any linear order into any other by swaps of neighbours."

Any linear order `le'` on a finite set is reached from any linear order `le` by a finite
sequence of steps, each of which replaces the current order `l` by `swapped l a b` for two
neighbours `a, b` of `l`.

Paper uses: none -/
theorem AdjacentSwap.step1 {A : Type} [Finite A] (le le' : A → A → Prop)
    (hle : IsLinOrd le) (hle' : IsLinOrd le') :
    Relation.ReflTransGen
      (fun l l' : A → A → Prop => ∃ a b, succOf l a b ∧ l' = swapped l a b) le le' := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h0 | hpos
  · have hempty : IsEmpty A := Fintype.card_eq_zero_iff.mp h0
    have h : le = le' := by funext x; exact hempty.elim x
    rw [h]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨e, he⟩ := AdjacentSwap.exists_equiv_fin hle hn
    obtain ⟨e', he'⟩ := AdjacentSwap.exists_equiv_fin hle' hn
    have h1 : le = fun x y => e x ≤ e y := by funext x y; exact propext (he x y)
    have h2 : le' = fun x y => (e.symm.trans e') (e x) ≤ (e.symm.trans e') (e y) := by
      funext x y
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact propext (he' x y)
    rw [h1, h2]
    exact AdjacentSwap.perm_chain (e.symm.trans e') e

/--
---
conclusion: Lax238815.AdjacentSwap.adjacent_swap
---
The paper's route: bubble sort turns any linear order into any other by swaps of neighbours.
Not in the paper: from right to left, each swap preserves the truth of the sentence, by the
condition on swaps, and exchanging the two orders gives the converse implication; from left
to right, the condition is an instance of invariance.
-/
theorem AdjacentSwap {ν κ : Type} (φ : Formula ν κ)
    (_hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ν κ))) :
    Invariant φ ↔
      ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (le : A → A → Prop)
        (a b : A), IsLinOrd le → succOf le a b →
          (expand 𝔄 le).Models φ → (expand 𝔄 (swapped le a b)).Models φ := by
  constructor
  · -- not in the paper: the direction from left to right is left unsaid; it is the
    -- definition of invariance applied to the linear orders `⪯` and `⪯^{ab}`
    intro hinv A _ _ 𝔄 le a b hle _ hmod
    have hlin : IsLinOrd (swapped le a b) := AdjacentSwap.swapped_isLinOrd hle a b
    exact (hinv A 𝔄 le (swapped le a b) hle hlin).mp hmod
  · intro hswap A _ _ 𝔄 le le' hle hle'
    -- paper: "Indeed, bubble sort turns any linear order into any other by swaps of
    -- neighbours."
    have hsort : ∀ l l' : A → A → Prop, IsLinOrd l → IsLinOrd l' →
        Relation.ReflTransGen
          (fun l l' : A → A → Prop => ∃ a b, succOf l a b ∧ l' = swapped l a b) l l' :=
      fun l l' hl hl' => AdjacentSwap.step1 l l' hl hl'
    -- not in the paper: along such a sequence of swaps the orders stay linear and `φ`
    -- stays true, by the assumption on swaps of neighbours
    have hpres : ∀ l l' : A → A → Prop, IsLinOrd l →
        Relation.ReflTransGen
          (fun l l' : A → A → Prop => ∃ a b, succOf l a b ∧ l' = swapped l a b) l l' →
        (expand 𝔄 l).Models φ → IsLinOrd l' ∧ (expand 𝔄 l').Models φ := by
      intro l l' hl hchain hmod
      induction hchain with
      | refl => exact ⟨hl, hmod⟩
      | tail _ hstep ih =>
        obtain ⟨a, b, hab, rfl⟩ := hstep
        exact ⟨AdjacentSwap.swapped_isLinOrd ih.1 a b, hswap A 𝔄 _ a b ih.1 hab ih.2⟩
    -- not in the paper: the converse implication, by the same argument for a sequence of
    -- swaps from `⪯'` to `⪯`
    exact ⟨fun h => (hpres le le' hle (hsort le le' hle hle') h).2,
      fun h => (hpres le' le hle' (hsort le' le hle' hle) h).2⟩

end Lax238815Proofs
