import Lax238815.OrderNonInvariance
import Lax238815.NonInvariance

set_option linter.unusedVariables.analyzeTactics true

/-!
# Order-non-invariance as finite satisfiability

A sentence `φ` over `{⪯}` is order-invariant if and only if `ψ_φ`, with `S(c, d)` replaced by
`c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)`, has no finite model that is ordered with respect to `{⪯}`. The
paper states this in one sentence, without proof.
The evident argument: it follows from the characterisation of order-successor-invariance by
`ψ_φ`: as `S` does not occur in `φ`, the conjunct `S(c, d)` is the only place where `ψ_φ` uses
`S`, and the formula that replaces it says with `⪯` alone that `d` is the successor of `c`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwapFormulas Lax238815.NonInvariance
open Lax238815.OrderNonInvariance

/-- The value of a term does not depend on the interpretation of the distinguished symbols. -/
theorem OrderNonInvariance.val_ord {ν κ A : Type} (𝔄 : Struct ν κ A)
    (ord' : OrdSym → A → A → Prop) (g : Var → A) (t : Term κ) :
    (Struct.mk 𝔄.rel 𝔄.const ord').val g t = 𝔄.val g t := by
  cases t <;> rfl

/-- The truth of a formula depends only on the interpretation of the distinguished symbols
that occur in it. -/
theorem OrderNonInvariance.sat_ord {ν κ A : Type} (𝔄 : Struct ν κ A)
    (ord' : OrdSym → A → A → Prop) (ψ : Formula ν κ)
    (h : ∀ o ∈ ψ.ordSyms, ord' o = 𝔄.ord o) (g : Var → A) :
    (Struct.mk 𝔄.rel 𝔄.const ord').Sat g ψ ↔ 𝔄.Sat g ψ := by
  induction ψ generalizing g with
  | verum => exact Iff.rfl
  | atom a =>
    cases a with
    | eq s t =>
      simp only [Struct.Sat, Struct.HoldsAtom, OrderNonInvariance.val_ord]
    | ord o s t =>
      have ho : ord' o = 𝔄.ord o := h o ⟨s, t, rfl⟩
      simp only [Struct.Sat, Struct.HoldsAtom, OrderNonInvariance.val_ord, ho]
    | rel P ts =>
      have hts : ts.map ((Struct.mk 𝔄.rel 𝔄.const ord').val g) = ts.map (𝔄.val g) :=
        List.map_congr_left (fun t _ => OrderNonInvariance.val_ord 𝔄 ord' g t)
      simp only [Struct.Sat, Struct.HoldsAtom, hts]
  | neg φ ih => exact not_congr (ih h g)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ (fun o ⟨s, t, hst⟩ => h o ⟨s, t, Or.inl hst⟩) g)
      (ihψ (fun o ⟨s, t, hst⟩ => h o ⟨s, t, Or.inr hst⟩) g)
  | or φ ψ ihφ ihψ =>
    exact or_congr
      (ihφ (fun o ⟨s, t, hst⟩ => h o ⟨s, t, Or.inl hst⟩) g)
      (ihψ (fun o ⟨s, t, hst⟩ => h o ⟨s, t, Or.inr hst⟩) g)
  | ex v φ ih => exact exists_congr (fun a => ih h _)
  | all v φ ih => exact forall_congr' (fun a => ih h _)
  | exGe n v φ ih =>
    exact exists_congr (fun s => and_congr Iff.rfl
      (forall_congr' (fun a => forall_congr' (fun _ => ih h _))))

/-- The replacement introduces no distinguished symbol: every distinguished symbol of
`φ[⪯/θ_⪯, S/θ_S]` occurs in `φ`. -/
theorem OrderNonInvariance.replace_ordSyms {ν κ : Type} (c d : κ) (φ : Formula ν κ) :
    (replace c d φ).ordSyms ⊆ φ.ordSyms := by
  induction φ with
  | verum => exact fun o ho => ho
  | atom a =>
    cases a with
    | eq s t => exact fun o ho => ho
    | ord o s t =>
      rcases o with i | i
      · by_cases hi : i = 1
        · subst hi
          rintro o ⟨s', t', h⟩
          simp [replace, thetaLe, Formula.atoms, Formula.le, Formula.eq] at h
          exact ⟨s, t, by rw [h.1]; rfl⟩
        · rintro o ⟨s', t', h⟩
          simp [replace, hi, Formula.atoms] at h
          exact ⟨s, t, by rw [h.1]; rfl⟩
      · by_cases hi : i = 1
        · subst hi
          rintro o ⟨s', t', h⟩
          simp [replace, thetaS, notIn, Formula.atoms, Formula.succ, Formula.eq] at h
          have ho : o = OrdSym.succ 1 := by
            rcases h with h | h | h
            · exact h.1
            · exact h.1
            · exact h.1
          exact ⟨s, t, by rw [ho]; rfl⟩
        · rintro o ⟨s', t', h⟩
          simp [replace, hi, Formula.atoms] at h
          exact ⟨s, t, by rw [h.1]; rfl⟩
    | rel P ts => exact fun o ho => ho
  | neg _ ih => exact ih
  | and φ ψ ihφ ihψ =>
    rintro o ⟨s, t, hst | hst⟩
    · obtain ⟨s', t', h⟩ := ihφ ⟨s, t, hst⟩
      exact ⟨s', t', Or.inl h⟩
    · obtain ⟨s', t', h⟩ := ihψ ⟨s, t, hst⟩
      exact ⟨s', t', Or.inr h⟩
  | or φ ψ ihφ ihψ =>
    rintro o ⟨s, t, hst | hst⟩
    · obtain ⟨s', t', h⟩ := ihφ ⟨s, t, hst⟩
      exact ⟨s', t', Or.inl h⟩
    · obtain ⟨s', t', h⟩ := ihψ ⟨s, t, hst⟩
      exact ⟨s', t', Or.inr h⟩
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih
  | exGe _ _ _ ih => exact ih

/-- The formula `c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)` holds if and only if the element named by `d`
is the successor, with respect to `⪯`, of the element named by `c`. -/
theorem OrderNonInvariance.sat_neighbours {ν κ A : Type} (𝔄 : Struct ν κ A) (c d : κ)
    (g : Var → A) :
    𝔄.Sat g (neighbours c d) ↔ succOf (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) := by
  simp [neighbours, Struct.Sat, Struct.HoldsAtom, Formula.lt, Formula.le, Struct.val, Term.x,
    succOf, strict]

/-- A sentence `φ` over `{⪯}` being given, `ψ_φ` has a finite model ordered with respect to
`{⪯, S}` if and only if `ψ_φ` with `S(c, d)` replaced has a finite model ordered with respect
to `{⪯}`. From left to right the model is the same. From right to left, `S` is reinterpreted
as the successor of `⪯`, which does not change the truth of `φ` and of `φ[⪯/θ_⪯, S/θ_S]`,
as `S` does not occur in them. -/
theorem OrderNonInvariance.finSat_psi_iff {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1} : Set (Formula ν κ))) (c d : κ) :
    FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ) ↔
      FinSat {OrdSym.le 1} (psiOrder c d φ) := by
  constructor
  · rintro ⟨A, hfin, hne, 𝔄, hOrd, hM⟩
    obtain ⟨le, -, hS, hle⟩ := hOrd.2 1 (Or.inr rfl)
    have hle1 : le = 𝔄.ord (.le 1) := hle (Or.inl rfl)
    refine ⟨A, hfin, hne, 𝔄, ⟨fun i hi => hOrd.1 i (Or.inl hi), ?_⟩, fun g => ?_⟩
    · intro i hi
      exact absurd hi (by simp)
    · have h := hM g
      have hcd : succOf (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) := by
        rw [← hle1, ← hS]
        exact h.1
      exact ⟨(OrderNonInvariance.sat_neighbours 𝔄 c d g).mpr hcd, h.2⟩
  · rintro ⟨A, hfin, hne, 𝔄, hOrd, hM⟩
    classical
    have hlin : IsLinOrd (𝔄.ord (.le 1)) := hOrd.1 1 rfl
    have hne1 : OrdSym.le 1 ≠ OrdSym.succ 1 := nofun
    have hupdLe : Function.update 𝔄.ord (.succ 1) (succOf (𝔄.ord (.le 1))) (.le 1) =
        𝔄.ord (.le 1) := Function.update_of_ne hne1 _ _
    have hupdS : Function.update 𝔄.ord (.succ 1) (succOf (𝔄.ord (.le 1))) (.succ 1) =
        succOf (𝔄.ord (.le 1)) := Function.update_self _ _ _
    have hagree : ∀ o ∈ φ.ordSyms,
        Function.update 𝔄.ord (.succ 1) (succOf (𝔄.ord (.le 1))) o = 𝔄.ord o := by
      intro o ho
      have ho1 : o = OrdSym.le 1 := hφ.2 ho
      rw [ho1]
      exact hupdLe
    refine ⟨A, hfin, hne,
      ⟨𝔄.rel, 𝔄.const, Function.update 𝔄.ord (.succ 1) (succOf (𝔄.ord (.le 1)))⟩,
      ⟨?_, ?_⟩, fun g => ?_⟩
    · intro i hi
      have hi1 : i = 1 := by simpa using hi
      subst hi1
      change IsLinOrd (Function.update 𝔄.ord (.succ 1) (succOf (𝔄.ord (.le 1))) (.le 1))
      rw [hupdLe]
      exact hlin
    · intro i hi
      have hi1 : i = 1 := by simpa using hi
      subst hi1
      exact ⟨𝔄.ord (.le 1), hlin, hupdS, fun _ => hupdLe.symm⟩
    · have h := hM g
      refine ⟨?_, (OrderNonInvariance.sat_ord 𝔄 _ φ hagree g).mpr h.2.1, fun hr => h.2.2 ?_⟩
      · have hcd : succOf (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) :=
          (OrderNonInvariance.sat_neighbours 𝔄 c d g).mp h.1
        change Function.update 𝔄.ord (.succ 1) (succOf (𝔄.ord (.le 1))) (.succ 1)
          (𝔄.const c) (𝔄.const d)
        rw [hupdS]
        exact hcd
      · exact (OrderNonInvariance.sat_ord 𝔄 _ (replace c d φ)
          (fun o ho => hagree o (OrderNonInvariance.replace_ordSyms c d φ ho)) g).mp hr

/-- Paper: "For order-invariance alone, `S` is unnecessary: replace `S(c, d)` in `ψ_φ` by
`c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)`."

The paper states this without proof. For a sentence `φ` over `{⪯}` and fresh constants
`c, d`: `φ` is order-invariant if and only if the sentence
`(c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S]` has no finite model that is ordered
with respect to `{⪯}`. The sentence refers to `ψ_φ` of the preceding characterisation of
order-successor-invariance, and relies on it.

Paper uses: Lax238815.NonInvariance.non_invariance -/
theorem OrderNonInvariance.step1 {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1} : Set (Formula ν κ)))
    (c d : κ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1} (psiOrder c d φ) := by
  have hφS : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ν κ)) :=
    ⟨hφ.1, fun o ho => Or.inl (hφ.2 ho)⟩
  exact (Lax238815.NonInvariance.non_invariance φ hφS c d hcd hc hd).trans
    (not_congr (OrderNonInvariance.finSat_psi_iff φ hφ c d))

/--
---
conclusion: Lax238815.OrderNonInvariance.order_non_invariance
assumptions:
  - Lax238815.NonInvariance.non_invariance
---
The paper states this in one sentence, without proof.
The evident argument: as `S` does not occur in `φ`, the conjunct `S(c, d)` is the only place
where `ψ_φ` uses `S`, and the formula that replaces it says with `⪯` alone that `d` is the
successor of `c`; so the characterisation of order-successor-invariance by `ψ_φ` carries over.
-/
theorem OrderNonInvariance {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1} : Set (Formula ν κ)))
    (c d : κ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1} (psiOrder c d φ) := by
  -- paper: "For order-invariance alone, S is unnecessary: replace S(c, d) in ψ_φ by
  -- c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)."
  have h1 : Invariant φ ↔ ¬ FinSat {OrdSym.le 1} (psiOrder c d φ) :=
    OrderNonInvariance.step1 φ hφ c d hcd hc hd
  exact h1

end Lax238815Proofs
