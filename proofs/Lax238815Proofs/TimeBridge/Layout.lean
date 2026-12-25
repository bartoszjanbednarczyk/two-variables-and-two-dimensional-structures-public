import Lax238815Proofs.TimeBridge.Doubling
import Lax238815Proofs.TimeBridge.Arith
import Lax434930Proofs.InclusionAux.CertificateBudget

/-!
# Laying out a bound, and the exponential bounds

A *layout* of a function `g` in `t` instructions is a deterministic stack program over the
one-letter alphabet that, on every input of length `n`, puts exactly `g(n)` symbols on one of
its stacks within `t(n)` instructions, under every bound on the stacks above `t(n)`. For every
polynomial `p`, the function `n ↦ 2 ^ p(n)` has a layout in `2 ^ r(n)` instructions for some
polynomial `r`: the polynomial constructor of lax-434930 lays out `p(n)` symbols in polynomial
space, hence in exponentially many instructions, and a doubling loop does the rest. The
embedding of the constructor into a larger set of stacks is adapted from
`InclusionAux/CertificateMachine.lean` of lax-434930 (Apache-2.0).
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux
open scoped Classical

noncomputable section

/-- A deterministic stack program over the one-letter alphabet that puts exactly `g n`
symbols on its stack `out`, on every input of length `n`, within `t n` instructions and
under every bound on the stacks above `t n`. -/
structure Layout (g t : ℕ → ℕ) where
  /-- The stacks of the program. -/
  K : Type
  /-- The states of the program. -/
  σ : Type
  [finiteK : Fintype K]
  [finiteσ : Fintype σ]
  /-- The program. -/
  code : Command K Unit σ
  /-- The initial state. -/
  start : σ
  /-- The stack that receives the symbols. -/
  out : K
  /-- The program lays out `g n` symbols within `t n` instructions. -/
  spec : ∀ (w : Word) (bound : ℕ), t w.length < bound →
    ∃ e, ExecT w bound code ⟨start, 0, fun _ => []⟩ e (t w.length) ∧
      e.store out = List.replicate (g w.length) ()

attribute [instance] Layout.finiteK Layout.finiteσ

/-- A layout of `g` in `t` instructions is a layout of `g` in `t'` instructions, for every
`t'` that is at least `t` everywhere. -/
def Layout.weaken {g t t' : ℕ → ℕ} (L : Layout g t) (h : ∀ n, t n ≤ t' n) : Layout g t' where
  K := L.K
  σ := L.σ
  code := L.code
  start := L.start
  out := L.out
  spec w bound hb := by
    obtain ⟨e, he, hout⟩ := L.spec w bound ((h _).trans_lt hb)
    exact ⟨e, he.weaken (h _), hout⟩

namespace ExpLayout

variable (p : Polynomial ℕ)

/-- The stacks: the registers of the polynomial constructor, the doubled stack (`false`)
and a temporary stack (`true`). -/
abbrev Key := UnaryPolynomial.Register p.natDegree ⊕ Bool

/-- The states: those of the polynomial constructor, and one bit for the doubling loop. -/
abbrev State := StackRoutines.Control Unit Unit ⊕ Bool

-- adapted from lax-434930 (Apache-2.0)
/-- The registers of the polynomial constructor among the stacks. -/
def keys : CommandEmbedding.KeyMap (UnaryPolynomial.Register p.natDegree) (Key p) where
  key := Sum.inl
  read := fun j => match j with | .inl k => some k | .inr _ => none
  read_key _ := rfl
  key_read j k h := by cases j <;> simp_all

-- adapted from lax-434930 (Apache-2.0)
/-- The state of the polynomial constructor inside a state. -/
def readState (s : State) : StackRoutines.Control Unit Unit :=
  match s with | .inl s => s | .inr _ => UnaryPolynomial.initial 0

/-- The bit of the doubling loop inside a state. -/
def readBit (s : State) : Bool :=
  match s with | .inl _ => false | .inr b => b

-- adapted from lax-434930 (Apache-2.0)
/-- The polynomial constructor of lax-434930 as a program over the larger set of stacks. -/
def polyCode : Command (Key p) Unit State :=
  CommandEmbedding.command (keys p) id id Sum.inl readState (CertificateBudget.code p)

/-- The program: lay out `p(n)` symbols, push one symbol on the doubled stack, and double
that stack once for every symbol laid out. -/
def code : Command (Key p) Unit State :=
  .seq (polyCode p) (.seq (.push (fun _ => .inr false) (fun _ => ()))
    (doubling Sum.inr readBit () (.inl .output) (.inr false) (.inr true)))

/-- The number of states of the compiled polynomial constructor. -/
def states : ℕ := Fintype.card (compile (polyCode p)).State

/-- The exponent of the number of instructions of the program. -/
def exponent : Polynomial ℕ :=
  Polynomial.C (states p) + (Polynomial.X + Polynomial.C 2) +
    (p + Polynomial.X + Polynomial.C 1) * Polynomial.C (Fintype.card (Key p)) +
    (p + Polynomial.C 4) + (Polynomial.C 9 * p + Polynomial.C 5) + Polynomial.C 2

/-- The value of the exponent at `n`. -/
private lemma exponent_eval (n : ℕ) : (exponent p).eval n =
    states p + (n + 2) + (p.eval n + n + 1) * Fintype.card (Key p) + (p.eval n + 4) +
      (9 * p.eval n + 5) + 2 := by
  simp [exponent]

/-- The arithmetic of the instruction count. -/
private lemma count_le (C n P k : ℕ) :
    C * (n + 2) * (2 ^ (P + n + 1)) ^ k + (1 + (16 * (2 ^ P * 1) + 9 * P + 2) + 1) + 1 ≤
      2 ^ (C + (n + 2) + (P + n + 1) * k + (P + 4) + (9 * P + 5) + 2) := by
  have h₁ : C * (n + 2) * (2 ^ (P + n + 1)) ^ k ≤ 2 ^ (C + (n + 2) + (P + n + 1) * k) := by
    have e : 2 ^ (C + (n + 2) + (P + n + 1) * k) =
        2 ^ C * 2 ^ (n + 2) * (2 ^ (P + n + 1)) ^ k := by ring
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le)
      le_rfl
  have h₂ : 16 * (2 ^ P * 1) = 2 ^ (P + 4) := by ring
  have h₃ : 9 * P + 5 ≤ 2 ^ (9 * P + 5) := (Nat.lt_two_pow_self).le
  have h₄ := three_pow_le (C + (n + 2) + (P + n + 1) * k) (P + 4) (9 * P + 5)
  omega

/-- The program lays out `2 ^ p(n)` symbols on the doubled stack within `2 ^ r(n)`
instructions, where `r` is the polynomial `exponent p`. -/
lemma spec (w : Word) (bound : ℕ) (hb : 2 ^ (exponent p).eval w.length < bound) :
    ∃ e, ExecT w bound (code p)
        ⟨Sum.inl (UnaryPolynomial.initial p.natDegree), 0, fun _ => []⟩ e
        (2 ^ (exponent p).eval w.length) ∧
      e.store (.inr false) = List.replicate (2 ^ p.eval w.length) () := by
  obtain ⟨n, hn⟩ : ∃ n, n = w.length := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = p.eval n + n + 1 := ⟨_, rfl⟩
  rw [← hn] at hb ⊢
  have hcount := count_le (states p) n (p.eval n) (Fintype.card (Key p))
  rw [← exponent_eval] at hcount
  have hpow : 2 ^ p.eval n * 1 < bound := by
    have : 2 ^ p.eval n * 1 ≤ 16 * (2 ^ p.eval n * 1) := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hSb : S ≤ bound := by
    have h₁ : S < 2 ^ S := Nat.lt_two_pow_self
    have h₂ : 2 ^ S ≤ 2 ^ (exponent p).eval n := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [exponent_eval]
      have : S ≤ S * Fintype.card (Key p) :=
        Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.mpr ⟨.inr false⟩)
      omega
    omega
  -- the polynomial constructor, in space `S`
  have h₁ := CertificateBudget.execution p w S (by omega) (by rw [← hn]; omega)
  have h₂ := CommandEmbedding.execution (keys p) id id Sum.inl readState (fun _ => rfl)
    (fun _ => rfl) (fun _ => []) w S (by intro j _; simp only [List.length_nil]; omega) h₁
  have h₃ := (execT_of_exec h₂).mono_bound hSb
  have hinit : CommandEmbedding.data (keys p) (id : Unit → Unit) (Sum.inl : _ → State)
      (fun _ => [])
      ⟨UnaryPolynomial.initial p.natDegree, 0, fun _ => []⟩ =
      ⟨Sum.inl (UnaryPolynomial.initial p.natDegree), 0, fun _ => []⟩ := by
    dsimp [CommandEmbedding.data]
    congr 1
    funext j
    cases j <;> rfl
  rw [hinit] at h₃
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = CommandEmbedding.data (keys p) (id : Unit → Unit)
    (Sum.inl : _ → State) (fun _ => []) (CertificateBudget.result p w) := ⟨_, rfl⟩
  rw [← hd₁] at h₃
  have hout₁ : d₁.store (.inl .output) = List.replicate (p.eval n) () := by
    simp [hd₁, CommandEmbedding.data, CommandEmbedding.store, keys,
      CertificateBudget.result_output, hn]
  have hbool₁ : ∀ b, d₁.store (.inr b) = [] := fun _ => by rw [hd₁]; rfl
  -- one symbol on the doubled stack
  have hg₂ : Good w bound (pushed d₁ (.inr false) ()) :=
    good_pushed h₃.good.2 _ _ (by rw [hbool₁]; simp only [List.length_nil]; omega)
  have hpush : ExecT w bound (.push (fun _ => .inr false) (fun _ => ())) d₁
      (pushed d₁ (.inr false) ()) 1 := .push d₁ _ _ h₃.good.2 hg₂
  have hctr₂ : (pushed d₁ (Sum.inr false) ()).store (.inl .output) =
      List.replicate (p.eval n) () := by
    simp [pushed, hout₁]
  -- the doubling loop
  obtain ⟨e, he, -, -, -, hdbl, -, -⟩ := doubling_spec (inj := (Sum.inr : Bool → State))
    (prj := readBit) (u := ()) (fun _ => rfl) (.inl .output) (.inr false) (.inr true)
    (by simp) (by simp) (by simp) w bound 1 (pushed d₁ (.inr false) ()) hg₂
    (by simp [pushed, hbool₁]) (by simp [pushed, hbool₁])
    (by rw [hctr₂]; simpa using hpow)
  rw [hctr₂] at he hdbl
  simp only [List.length_replicate] at he hdbl
  have h₃' : ExecT w bound (polyCode p)
      ⟨Sum.inl (UnaryPolynomial.initial p.natDegree), 0, fun _ => []⟩ d₁
      (states p * (n + 2) * (2 ^ (p.eval n + n + 1)) ^ Fintype.card (Key p)) := by
    have h := h₃
    rw [Fintype.card_unit, ← hn, hS] at h
    exact h
  exact ⟨e, (ExecT.seq h₃' (ExecT.seq hpush he)).weaken hcount, by simpa using hdbl⟩

end ExpLayout

/-- For every polynomial `p`, the function `n ↦ 2 ^ p(n)` has a layout in `2 ^ r(n)`
instructions, where `r` is the polynomial `ExpLayout.exponent p`. -/
def expLayout (p : Polynomial ℕ) :
    Layout (fun n => 2 ^ p.eval n) (fun n => 2 ^ (ExpLayout.exponent p).eval n) where
  K := ExpLayout.Key p
  σ := ExpLayout.State
  code := ExpLayout.code p
  start := Sum.inl (UnaryPolynomial.initial p.natDegree)
  out := .inr false
  spec := ExpLayout.spec p

end

end Lax238815Proofs.TimeBridge
