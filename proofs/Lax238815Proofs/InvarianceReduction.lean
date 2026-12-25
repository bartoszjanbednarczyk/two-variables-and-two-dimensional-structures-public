import Lax238815.InvarianceReduction
import Lax238815Proofs.FormulaFacts

/-!
# Finite validity as the order-invariance of an implication

For a sentence `φ` of `FO²[∅]` and a predicate `P` that does not occur in `φ`, the sentence
`(¬φ) → ψ_<`, where `ψ_< = ∃x (P(x) ∧ ∀y (y ⪯₁ x))`, is order-invariant if and only if `φ`
holds in every finite structure with at least two elements. This is Lemma 3.1 of Bednarczyk
and Grange, *About the Expressive Power and Complexity of Order-Invariance with Two
Variables* (2025).

The proof uses `sat_congr_atoms` and `sat_congr_asg` of `Lax238815Proofs.FormulaFacts`: the
truth of a formula depends only on the truth of its atoms and on the values of its free
variables. The auxiliary facts:

* `isLinOrd_rank`, `exists_linOrd_max`: an injective map into `ℕ` gives a linear order, and
  every finite type has a linear order with a prescribed largest element;
* `no_ord_atoms`: a sentence of `FO²[∅]` has no atom with a distinguished symbol.
-/

namespace Lax238815Proofs.InvarianceReduction

open Lax238815.Syntax Lax238815.Semantics Lax238815.Invariance
open Lax238815.FiniteValidity Lax238815.OrderedStructures
open Lax238815.InvarianceReduction
open Lax238815Proofs.FormulaFacts (sat_congr_atoms sat_congr_asg)

variable {ν κ : Type}

/-- An injective rank into ℕ gives a linear order. -/
theorem isLinOrd_rank {A : Type} (r : A → ℕ) (hr : Function.Injective r) :
    IsLinOrd (fun a b => r a ≤ r b) where
  refl _ := le_rfl
  antisymm _ _ h1 h2 := hr (le_antisymm h1 h2)
  trans _ _ _ h1 h2 := le_trans h1 h2
  total _ _ := le_total _ _

/-- Every finite type has a linear order with a prescribed maximum. -/
theorem exists_linOrd_max {A : Type} [Finite A] (m : A) :
    ∃ le : A → A → Prop, IsLinOrd le ∧ ∀ y, le y m := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let r : A → ℕ := fun a => if a = m then n else (e a : ℕ)
  refine ⟨fun a b => r a ≤ r b, isLinOrd_rank r ?_, fun y => ?_⟩
  · intro a b hab
    by_cases ha : a = m <;> by_cases hb : b = m
    · rw [ha, hb]
    · simp only [r, ha, hb, if_true, if_false] at hab
      exact absurd hab (ne_of_gt (e b).isLt)
    · simp only [r, ha, hb, if_true, if_false] at hab
      exact absurd hab (ne_of_lt (e a).isLt)
    · simp only [r, ha, hb, if_false] at hab
      exact e.injective (Fin.ext hab)
  · simp only [r, if_pos rfl]
    split_ifs
    · exact le_rfl
    · exact le_of_lt (e y).isLt

/-- A sentence of `FO²[∅]` has no atoms with distinguished symbols. -/
theorem no_ord_atoms (φ : Formula ν κ) (hφ : φ ∈ (FO2 ∅ : Set (Formula ν κ))) :
    ∀ o s t, Atom.ord o s t ∉ φ.atoms := by
  intro o s t h
  have := hφ.1.2 (show o ∈ φ.ordSyms from ⟨s, t, h⟩)
  simp at this

/--
---
conclusion: Lax238815.InvarianceReduction.invariance_reduction
---
If `φ` holds in every finite structure with at least two elements, then `(¬φ) → ψ_<` holds
in every ordered expansion of such a structure, and a structure with one element has only
one linear order. Conversely, in a finite structure with two distinct elements `a` and `b`
that falsifies `φ`, let `P` hold of `a` alone: then `ψ_<` holds under an order with the
largest element `a` and fails under an order with the largest element `b`.
-/
theorem _root_.Lax238815Proofs.InvarianceReduction (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 ∅ : Set (Formula ν κ))) (P : ν) (hP : ∀ k, (P, k) ∉ φ.preds) :
    Invariant (Formula.imp (.neg φ) (psiMax P)) ↔ ValidAtLeastTwo φ := by
  classical
  have hsent : φ.freeVars = ∅ := hφ.1.1
  have hnoord := no_ord_atoms φ hφ
  -- truth of φ is not affected by the expansion
  have hexp : ∀ {A : Type} (𝔄 : Struct ν κ A) (le : A → A → Prop) g,
      ((expand 𝔄 le).Sat g φ ↔ 𝔄.Sat g φ) := by
    intro A 𝔄 le g
    refine sat_congr_atoms _ _ φ (fun a ha g => ?_) g
    cases a with
    | eq s t => rfl
    | ord o s t => exact absurd ha (hnoord o s t)
    | rel Q ts => rfl
  constructor
  · -- (→): contrapositive
    intro hI A _ 𝔄 ⟨a, b, hab⟩ g0
    by_contra hfail
    have : Nonempty A := ⟨a⟩
    have hfail' : ∀ g, ¬ 𝔄.Sat g φ := fun g hg =>
      hfail ((sat_congr_asg 𝔄 φ g g0 (by simp [hsent])).1 hg)
    let 𝔅 : Struct ν κ A :=
      { rel := fun Q l => if Q = P then l = [a] else 𝔄.rel Q l
        const := 𝔄.const
        ord := 𝔄.ord }
    have hB : ∀ g, (𝔅.Sat g φ ↔ 𝔄.Sat g φ) := by
      refine sat_congr_atoms _ _ φ (fun at_ ha g => ?_)
      cases at_ with
      | eq s t => rfl
      | ord o s t => rfl
      | rel Q ts =>
          have hQ : Q ≠ P := by
            rintro rfl
            exact hP ts.length ⟨ts, ha, rfl⟩
          have hval : 𝔅.val g = 𝔄.val g := by funext t; cases t <;> rfl
          simp only [Struct.HoldsAtom, hval]
          simp [𝔅, hQ]
    obtain ⟨le1, hle1, hmax1⟩ := exists_linOrd_max a
    obtain ⟨le2, hle2, hmax2⟩ := exists_linOrd_max b
    have h := hI A 𝔅 le1 le2 hle1 hle2
    have hL : (expand 𝔅 le1).Models (Formula.imp (.neg φ) (psiMax P)) := by
      intro g
      refine Or.inr ⟨a, ?_, fun y => ?_⟩
      · simp [Struct.HoldsAtom, Struct.Sat, expand, 𝔅, Struct.val, Formula.rel, Term.x]
      · simp [Struct.HoldsAtom, Struct.Sat, expand, Struct.val, Formula.le, Term.x, Term.y,
          hmax1]
    have hR := h.1 hL (fun _ => a)
    rcases hR with hnn | ⟨x, hPx, hall⟩
    · exact hnn fun hφ' => hfail' _ (((hexp 𝔅 le2 _).1 hφ' |> (hB _).1))
    · have hxa : x = a := by
        simpa [Struct.HoldsAtom, Struct.Sat, expand, 𝔅, Struct.val, Formula.rel, Term.x]
          using hPx
      have hba : le2 b a := by
        have := hall b
        simpa [Struct.HoldsAtom, Struct.Sat, expand, Struct.val, Formula.le, Term.x, Term.y,
          hxa] using this
      exact hab (hle2.antisymm a b (hmax2 a) hba)
  · -- (←)
    intro hV A _ _ 𝔄 le le' hle hle'
    by_cases h2 : ∃ a b : A, a ≠ b
    · have hM := hV A 𝔄 h2
      have key : ∀ l : A → A → Prop,
          (expand 𝔄 l).Models (Formula.imp (.neg φ) (psiMax P)) :=
        fun l g => Or.inl fun hn => hn ((hexp 𝔄 l g).2 (hM g))
      exact ⟨fun _ => key le', fun _ => key le⟩
    · push Not at h2
      have : le = le' := by
        funext a b
        rw [h2 a b]
        exact propext ⟨fun _ => hle'.refl b, fun _ => hle.refl b⟩
      rw [this]

end Lax238815Proofs.InvarianceReduction
