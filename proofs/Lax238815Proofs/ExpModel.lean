import Lax238815.ExpModel
import Lax238815.Confine
import Lax238815.Shrink
import Lax238815.TypeCount
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The exponential-model property for one order and one foreign successor

A sentence `φ` of `FO²[{⪯₁, S₂}]` in Scott normal form that has a finite ordered model has one
of size `2 ^ O(|φ|)`. The paper's proof combines two further lemmas of Section 3: a finite model is
first rewired so that a set `W` of size `O(|φ|³ · N₁)` holds every remote witness and the
bottommost and the topmost element (confining), and is then shrunk to at most
`|W| · (N₂ + 1)²` elements (shrinking). As the numbers `N₁` and `N₂` of `1`-types and of
`2`-types are exponential in `|φ|`, this size is `2 ^ O(|φ|)`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.FixedWitnesses

/-- In a model of the sentence built from `χ` and `χs`, every element has a witness for every
existential conjunct `χs i`, and the witness differs from the element. -/
theorem ExpModel.exists_witness {ν κ A : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (𝔄 : Struct ν κ A) (hmod : 𝔄.Models (scott χ χs)) (a : A)
    (i : Fin m) : ∃ b, b ≠ a ∧ 𝔄.Sat (asg a b) (χs i) := by
  have h2 : 𝔄.Sat (fun _ => a) (Formula.bigAnd (List.ofFn fun i =>
      .all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (χs i))))) := (hmod fun _ => a).2
  have h3 : 𝔄.Sat (fun _ => a)
      (.all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (χs i)))) :=
    (FormulaFacts.sat_bigAnd 𝔄 _ _).1 h2 _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := h3 a
  rw [FormulaFacts.update_update] at hb
  exact ⟨b, fun hba => hb.1 hba.symm, hb.2⟩

/-- A finite ordered model of the sentence built from `χ` and `χs`, taken with an order `⪯₂`
that induces `S₂` and with fixed witnesses, by the convention of the setup of Section 3.

Paper: "Let $\strA \models \varphi$ be finite."
Paper uses: none -/
theorem ExpModel.step1 {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hsat : FinSat O (scott χ χs)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A), Nonempty (Model χ χs A) := by
  obtain ⟨A, hA, hA', 𝔄, hord, hmod⟩ := hsat
  obtain ⟨le, hlin, hsucc, -⟩ := hord.2 2 (Or.inr rfl)
  choose w hw using fun a i => ExpModel.exists_witness χ χs 𝔄 hmod a i
  refine ⟨A, hA, hA', ⟨?_⟩⟩
  exact
    { str := 𝔄
      ordered := hord
      models := hmod
      le₂ := le
      le₂_linear := hlin
      le₂_succ := hsucc
      wit := w
      wit_ne := fun a i => (hw a i).1
      wit_sat := fun a i => (hw a i).2 }

/-- Confining: every model can be rewired so that a set `W` of size `O(|φ|³ · N₁)` holds every
remote witness and the bottommost and the topmost element.

Paper: "Lemma~\ref{lem:confine} provides $\strB \models \varphi$ and a set~$\rmW$ of size
$O(|\varphi|^3\rmN_1)$ holding every remote witness and the bottommost and the topmost element
of~$\domB$."
Paper uses: Lax238815.Confine.confine -/
theorem ExpModel.step2 : ∃ c₁ : ℕ, ∀ {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ), IsNormalForm O χ χs →
    ∀ (A : Type) [Finite A] [Nonempty A] (_ : Model χ χs A),
    ∃ (𝔅 : Model χ χs A) (W : Set A),
      W.ncard ≤ c₁ * (scott χ χs).size ^ 3 * N₁ (scott χ χs) ∧
      (∀ b, 𝔅.Bottommost b → b ∈ W) ∧ (∀ b, 𝔅.Topmost b → b ∈ W) ∧
      (∀ a i, 𝔅.RemoteWitness a i → 𝔅.wit a i ∈ W) := by
  obtain ⟨c, h⟩ := Lax238815.Confine.confine
  refine ⟨c, ?_⟩
  intro ν κ m χ χs hφ A _ _ 𝔄
  obtain ⟨𝔅, W, hW, hbot, htop, hrem, -⟩ := h χ χs hφ A 𝔄
  exact ⟨𝔅, W, hW, hbot, htop, hrem⟩

/-- Shrinking: a model whose set `W` has size at most `c₁ · |φ|³ · N₁` gives a model of size at
most `c₁ · |φ|³ · N₁ · (N₂ + 1)²`.

Paper: "Lemma~\ref{lem:shrink} then yields a model of size
$O(|\varphi|^3 \cdot \rmN_1 \cdot \rmN_2^2)$,"
Paper uses: Lax238815.Shrink.shrink -/
theorem ExpModel.step3 {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (A : Type) [Finite A] [Nonempty A] (𝔅 : Model χ χs A)
    (W : Set A) (c₁ : ℕ)
    (hW : W.ncard ≤ c₁ * (scott χ χs).size ^ 3 * N₁ (scott χ χs))
    (hbot : ∀ b, 𝔅.Bottommost b → b ∈ W) (htop : ∀ b, 𝔅.Topmost b → b ∈ W)
    (hrem : ∀ a i, 𝔅.RemoteWitness a i → 𝔅.wit a i ∈ W) :
    ∃ (B : Type) (_ : Finite B) (_ : Nonempty B) (ℭ : Struct ν κ B),
      Ordered O ℭ ∧ ℭ.Models (scott χ χs) ∧
        Nat.card B ≤
          c₁ * (scott χ χs).size ^ 3 * N₁ (scott χ χs) * (N₂ (scott χ χs) + 1) ^ 2 := by
  obtain ⟨B, hB, hB', ℭ, hord, hmod, hcard⟩ :=
    Lax238815.Shrink.shrink χ χs hφ A 𝔅 W hbot htop hrem
  exact ⟨B, hB, hB', ℭ, hord, hmod, hcard.trans (Nat.mul_le_mul_right _ hW)⟩

/-- The set `{⪯₁, S₂}` of distinguished symbols is finite. -/
theorem ExpModel.O_finite : (O : Set OrdSym).Finite :=
  (Set.finite_singleton (OrdSym.succ 2)).insert (OrdSym.le 1)

/-- If `n₁` and `n₂` are at most `2 ^ (c₂ * s)`, then `c₁ * s ^ 3 * n₁ * (n₂ + 1) ^ 2` is at
most `2 ^ (c * s)` for a constant `c` that depends on `c₁` and `c₂` only. -/
theorem ExpModel.exp_bound (c₁ c₂ s n₁ n₂ : ℕ) (h1 : n₁ ≤ 2 ^ (c₂ * s))
    (h2 : n₂ ≤ 2 ^ (c₂ * s)) :
    c₁ * s ^ 3 * n₁ * (n₂ + 1) ^ 2 ≤ 2 ^ ((c₁ + 3 + c₂ + (c₂ + 1) * 2) * s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have ha : c₁ ≤ 2 ^ (c₁ * s) :=
      Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hs))
    have hb : s ^ 3 ≤ 2 ^ (3 * s) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3).trans_eq (Nat.pow_mul' 2 3 s).symm
    have hc : n₂ + 1 ≤ 2 ^ ((c₂ + 1) * s) :=
      calc n₂ + 1 ≤ 2 ^ (c₂ * s) + 2 ^ (c₂ * s) := Nat.add_le_add h2 Nat.one_le_two_pow
        _ = 2 ^ (c₂ * s + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ ((c₂ + 1) * s) :=
          Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hd : (n₂ + 1) ^ 2 ≤ 2 ^ ((c₂ + 1) * s * 2) :=
      (Nat.pow_le_pow_left hc 2).trans_eq (Nat.pow_mul 2 ((c₂ + 1) * s) 2).symm
    have he : (c₁ + 3 + c₂ + (c₂ + 1) * 2) * s
        = c₁ * s + 3 * s + c₂ * s + (c₂ + 1) * s * 2 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (c₂ + 1) 2 s]
    calc c₁ * s ^ 3 * n₁ * (n₂ + 1) ^ 2
        ≤ 2 ^ (c₁ * s) * 2 ^ (3 * s) * 2 ^ (c₂ * s) * 2 ^ ((c₂ + 1) * s * 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) h1) hd
      _ = 2 ^ ((c₁ + 3 + c₂ + (c₂ + 1) * 2) * s) := by
          rw [he, Nat.pow_add, Nat.pow_add, Nat.pow_add]

/-- The size `c₁ · |φ|³ · N₁ · (N₂ + 1)²` is `2 ^ O(|φ|)`, as `N₁` and `N₂` are exponential
in `|φ|`. The clause cites nothing; that it rests on the observation on the number of types,
stated in the preliminaries and again in the setup of Section 3 ("both exponential in |φ|"),
is a reading.

Paper: "which~is~$2^{O(|\varphi|)}$."
Paper uses: Lax238815.TypeCount.type_count -/
theorem ExpModel.step4 (c₁ : ℕ) : ∃ c : ℕ, ∀ {ν κ : Type} (φ : Formula ν κ),
    InNormalForm O φ →
    c₁ * φ.size ^ 3 * N₁ φ * (N₂ φ + 1) ^ 2 ≤ 2 ^ (c * φ.size) := by
  obtain ⟨c₂, h⟩ := Lax238815.TypeCount.type_count O ExpModel.O_finite
  refine ⟨c₁ + 3 + c₂ + (c₂ + 1) * 2, ?_⟩
  intro ν κ φ hφ
  obtain ⟨-, h1, -, h2⟩ := h φ hφ
  exact ExpModel.exp_bound c₁ c₂ φ.size (N₁ φ) (N₂ φ) h1 h2

/--
---
conclusion: Lax238815.ExpModel.exp_model
assumptions:
  - Lax238815.Confine.confine
  - Lax238815.Shrink.shrink
  - Lax238815.TypeCount.type_count
---
A finite model is confined and then shrunk. The resulting size `O(|φ|³ · N₁ · N₂²)` is
`2 ^ O(|φ|)`, since the numbers `N₁` and `N₂` of types are exponential in `|φ|`.
-/
theorem ExpModel : ∃ c : ℕ, ∀ {ν κ : Type} (φ : Formula ν κ),
    InNormalForm O φ → FinSat O φ →
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ν κ A),
      Ordered O 𝔄 ∧ 𝔄.Models φ ∧ Nat.card A ≤ 2 ^ (c * φ.size) := by
  -- not in the paper: the constants of the two `O(·)` are fixed before the sentence
  obtain ⟨c₁, hconfine⟩ := ExpModel.step2
  obtain ⟨c, hexp⟩ := ExpModel.step4 c₁
  refine ⟨c, ?_⟩
  intro ν κ φ hφ hsat
  -- φ is the sentence built from its universal conjunct χ and existential conjuncts χs
  obtain ⟨m, χ, χs, hnf, rfl⟩ := hφ
  -- paper: "Let 𝔄 ⊨ φ be finite."
  obtain ⟨A, hA, hA', ⟨𝔄⟩⟩ := ExpModel.step1 χ χs hsat
  -- paper: "Lemma 3.3 provides 𝔅 ⊨ φ and a set W of size O(|φ|³ N₁) holding every remote
  -- witness and the bottommost and the topmost element of B."
  obtain ⟨𝔅, W, hW, hbot, htop, hrem⟩ := @hconfine ν κ m χ χs hnf A hA hA' 𝔄
  -- paper: "Lemma 3.4 then yields a model of size O(|φ|³ · N₁ · N₂²),"
  obtain ⟨B, hB, hB', ℭ, hord, hmod, hcard⟩ :=
    @ExpModel.step3 ν κ m χ χs hnf A hA hA' 𝔅 W c₁ hW hbot htop hrem
  -- paper: "which is 2^{O(|φ|)}."
  have hsize : c₁ * (scott χ χs).size ^ 3 * N₁ (scott χ χs) * (N₂ (scott χ χs) + 1) ^ 2
      ≤ 2 ^ (c * (scott χ χs).size) := hexp (scott χ χs) ⟨m, χ, χs, hnf, rfl⟩
  exact ⟨B, hB, hB', ℭ, hord, hmod, hcard.trans hsize⟩

end Lax238815Proofs
