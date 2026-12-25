import Lax238815.LinesOfModel

/-!
# Facts about the models of Section 6 and about extremal elements

Elementary facts about the models `Lax238815.LinesOfModel.Model` of a sentence in Scott normal
form over `⪯₁`, `⪯₂` and `S₂`, and about the extremal elements of a set
(`Lax238815.ProcessingLine.extremal`), used by several proofs on the lines of a model:

* in a model, `⪯₂` is a linear order and `S₂` is its successor relation (`le₂_linear`,
  `succ_eq`);
* the extremal elements of a set belong to the set, and an element of a subset that is
  extremal in the set is extremal in the subset (`extremal_subset`, `extremal_anti`).
-/

namespace Lax238815Proofs.LineFacts

open Lax238815.Syntax Lax238815.OrderedStructures
open Lax238815.ProcessingLine Lax238815.LinesOfModel

/-! ### The orders of a model -/

/-- In a model, `⪯₂` is a linear order. -/
theorem le₂_linear {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) :
    IsLinOrd (𝔄.str.ord (.le 2)) :=
  𝔄.ordered.1 2 (Or.inr (Or.inl rfl))

/-- In a model, `S₂` is the successor relation of `⪯₂`. -/
theorem succ_eq {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) :
    𝔄.str.ord (.succ 2) = succOf (𝔄.str.ord (.le 2)) := by
  obtain ⟨le, _, hsucc, hle⟩ := 𝔄.ordered.2 2 (Or.inr (Or.inr rfl))
  rw [hsucc, hle (Or.inr (Or.inl rfl))]

/-! ### Extremal elements -/

/-- The extremal elements of a set belong to it. -/
theorem extremal_subset {V : Type} (le : V → V → Prop) (n : ℕ) (η : Extreme) (X : Set V) :
    extremal le n η X ⊆ X := by
  cases η <;> exact fun b hb => hb.1

/-- An element of `X ⊆ Y` that is extremal in `Y` is extremal in `X`. -/
theorem extremal_anti {A : Type} [Finite A] (le : A → A → Prop) (k : ℕ)
    (η : Extreme) {X Y : Set A} (hXY : X ⊆ Y) {b : A} (hbX : b ∈ X)
    (hb : b ∈ extremal le k η Y) : b ∈ extremal le k η X := by
  cases η
  · have hsub : {c | c ∈ X ∧ strict le c b} ⊆ {c | c ∈ Y ∧ strict le c b} :=
      fun c hc => ⟨hXY hc.1, hc.2⟩
    exact ⟨hbX, lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) hb.2⟩
  · have hsub : {c | c ∈ X ∧ strict le b c} ⊆ {c | c ∈ Y ∧ strict le b c} :=
      fun c hc => ⟨hXY hc.1, hc.2⟩
    exact ⟨hbX, lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) hb.2⟩

end Lax238815Proofs.LineFacts
