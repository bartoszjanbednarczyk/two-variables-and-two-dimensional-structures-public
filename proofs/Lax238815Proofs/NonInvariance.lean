import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Insert
import Lax238815.NonInvariance
import Lax238815.AdjacentSwap
import Lax238815.SwapDefinable
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Non-invariance as finite satisfiability

A sentence `φ` over `⪯` and `S` is order-successor-invariant if and only if
`ψ_φ = S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S]` has no finite ordered model, where `c, d` are fresh
constants. The paper's proof has two steps. In every ordered structure with `S(c, d)`, the
formulas `θ_⪯` and `θ_S` define the order with `c` and `d` swapped and its successor, so
`φ[⪯/θ_⪯, S/θ_S]` says there that `φ` holds after the swap. By Observation 4.2, invariance
is preservation of the truth of `φ` under swaps of neighbours, and a finite ordered model of
`ψ_φ` is exactly a swap of two neighbours, named by `c` and `d`, that does not preserve it.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwapFormulas Lax238815.SwappedOrder
open Lax238815.NonInvariance

/-- The expansion keeps the interpretation of `⪯ᵢ` for `i ≠ 1`. -/
theorem NonInvariance.expand_ord_le {ν κ A : Type} (𝔄 : Struct ν κ A) (le : A → A → Prop)
    {i : ℕ} (hi : i ≠ 1) : (expand 𝔄 le).ord (.le i) = 𝔄.ord (.le i) := by
  simp only [expand]
  split
  · rename_i h
    exact absurd (OrdSym.le.inj h) hi
  · rename_i h
    exact OrdSym.noConfusion h
  · rfl

/-- The expansion keeps the interpretation of `Sᵢ` for `i ≠ 1`. -/
theorem NonInvariance.expand_ord_succ {ν κ A : Type} (𝔄 : Struct ν κ A) (le : A → A → Prop)
    {i : ℕ} (hi : i ≠ 1) : (expand 𝔄 le).ord (.succ i) = 𝔄.ord (.succ i) := by
  simp only [expand]
  split
  · rename_i h
    exact OrdSym.noConfusion h
  · rename_i h
    exact absurd (OrdSym.succ.inj h) hi
  · rfl

/-- The replacement keeps the atoms of `⪯ᵢ` for `i ≠ 1`. -/
theorem NonInvariance.replace_le {ν κ : Type} (c d : κ) {i : ℕ} (hi : i ≠ 1) (s t : Term κ) :
    replace (ν := ν) c d (.atom (.ord (.le i) s t)) = .atom (.ord (.le i) s t) := by
  unfold replace
  split <;> first | rfl | simp_all

/-- The replacement keeps the atoms of `Sᵢ` for `i ≠ 1`. -/
theorem NonInvariance.replace_succ {ν κ : Type} (c d : κ) {i : ℕ} (hi : i ≠ 1)
    (s t : Term κ) :
    replace (ν := ν) c d (.atom (.ord (.succ i) s t)) = .atom (.ord (.succ i) s t) := by
  unfold replace
  split <;> first | rfl | simp_all

/-- Not in the paper: the standard fact behind "the formulas define the relations". If, in
`(𝔄, ⪯, S)`, the formulas `θ_⪯(x, y)` and `θ_S(x, y)` define the swapped order
`⪯^{cd}` and its successor, then `φ[⪯/θ_⪯, S/θ_S]` holds in `(𝔄, ⪯, S)` if and only if
`φ` holds in `(𝔄, ⪯^{cd}, S^{cd})`, under every assignment.

Paper uses: none -/
theorem NonInvariance.replace_sat {ν κ A : Type} (φ : Formula ν κ) (c d : κ)
    (𝔄 : Struct ν κ A) (le : A → A → Prop)
    (hdef : ∀ a b : A,
      ((expand 𝔄 le).Sat (asg a b) (thetaLe c d Term.x Term.y) ↔
        swapped le (𝔄.const c) (𝔄.const d) a b) ∧
      ((expand 𝔄 le).Sat (asg a b) (thetaS c d Term.x Term.y) ↔
        succOf (swapped le (𝔄.const c) (𝔄.const d)) a b)) :
    ∀ g : Var → A, (expand 𝔄 le).Sat g (replace c d φ) ↔
      (expand 𝔄 (swapped le (𝔄.const c) (𝔄.const d))).Sat g φ := by
  induction φ with
  | verum => exact fun _ => Iff.rfl
  | atom a =>
    intro g
    cases a with
    | eq s t => exact Iff.rfl
    | rel P ts => exact Iff.rfl
    | ord o s t =>
      cases o with
      | le i =>
        by_cases hi : i = 1
        · subst hi
          exact (hdef ((expand 𝔄 le).val g s) ((expand 𝔄 le).val g t)).1
        · rw [NonInvariance.replace_le c d hi]
          show (expand 𝔄 le).ord (.le i) _ _ ↔ (expand 𝔄 _).ord (.le i) _ _
          rw [NonInvariance.expand_ord_le 𝔄 le hi, NonInvariance.expand_ord_le 𝔄 _ hi]
          exact Iff.rfl
      | succ i =>
        by_cases hi : i = 1
        · subst hi
          exact (hdef ((expand 𝔄 le).val g s) ((expand 𝔄 le).val g t)).2
        · rw [NonInvariance.replace_succ c d hi]
          show (expand 𝔄 le).ord (.succ i) _ _ ↔ (expand 𝔄 _).ord (.succ i) _ _
          rw [NonInvariance.expand_ord_succ 𝔄 le hi, NonInvariance.expand_ord_succ 𝔄 _ hi]
          exact Iff.rfl
  | neg φ ih => exact fun g => not_congr (ih g)
  | and φ ψ ihφ ihψ => exact fun g => and_congr (ihφ g) (ihψ g)
  | or φ ψ ihφ ihψ => exact fun g => or_congr (ihφ g) (ihψ g)
  | ex v φ ih => exact fun g => exists_congr fun a => ih _
  | all v φ ih => exact fun g => forall_congr' fun a => ih _
  | exGe n v φ ih =>
    exact fun g => exists_congr fun s => and_congr Iff.rfl (forall₂_congr fun a _ => ih _)

/-- Not in the paper: the expansion `(𝔄, ⪯, S)` of a structure by a linear order and its
successor is an ordered structure, which the definition of invariance takes for granted.

Paper uses: none -/
theorem NonInvariance.expand_ordered {ν κ A : Type} (𝔄 : Struct ν κ A) {le : A → A → Prop}
    (hle : IsLinOrd le) : Ordered {OrdSym.le 1, OrdSym.succ 1} (expand 𝔄 le) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi1 : i = 1 := by simpa using hi
    subst hi1
    exact hle
  · have hi1 : i = 1 := by simpa using hi
    subst hi1
    exact ⟨le, hle, rfl, fun _ => rfl⟩

/-- Not in the paper: conversely, a structure that is ordered with respect to `{⪯, S}` is the
expansion of itself by its own order and the successor of that order.

Paper uses: none -/
theorem NonInvariance.expand_self {ν κ A : Type} (𝔄 : Struct ν κ A)
    (hord : Ordered {OrdSym.le 1, OrdSym.succ 1} 𝔄) : expand 𝔄 (𝔄.ord (.le 1)) = 𝔄 := by
  obtain ⟨le, _, hS, hl⟩ := hord.2 1 (by simp)
  have hl' : le = 𝔄.ord (.le 1) := hl (by simp)
  subst hl'
  have hordEq : (expand 𝔄 (𝔄.ord (.le 1))).ord = 𝔄.ord := by
    funext o
    simp only [expand]
    split
    · rfl
    · exact hS.symm
    · rfl
  cases 𝔄
  simp only [expand] at hordEq ⊢
  rw [hordEq]

/-- The value of a term depends only on the interpretation of its constants. -/
theorem NonInvariance.val_congr_consts {ν κ A : Type} (𝔄 𝔅 : Struct ν κ A) (g : Var → A)
    (t : Term κ) (h : ∀ k ∈ t.consts, 𝔅.const k = 𝔄.const k) : 𝔅.val g t = 𝔄.val g t := by
  cases t with
  | var v => rfl
  | const k => exact h k rfl

/-- Two structures with the same predicate relations and the same distinguished relations that
agree on the constants of a formula agree on the formula. -/
theorem NonInvariance.sat_congr_consts {ν κ A : Type} (𝔄 𝔅 : Struct ν κ A)
    (hrel : 𝔅.rel = 𝔄.rel) (hord : 𝔅.ord = 𝔄.ord) (φ : Formula ν κ) :
    (∀ k ∈ φ.consts, 𝔅.const k = 𝔄.const k) → ∀ g : Var → A, 𝔅.Sat g φ ↔ 𝔄.Sat g φ := by
  induction φ with
  | verum => exact fun _ _ => Iff.rfl
  | atom a =>
    intro h g
    have hval : ∀ t ∈ a.terms, 𝔅.val g t = 𝔄.val g t :=
      fun t ht => NonInvariance.val_congr_consts 𝔄 𝔅 g t
        (fun k hk => h k ⟨a, rfl, t, ht, hk⟩)
    cases a with
    | eq s t =>
      show 𝔅.val g s = 𝔅.val g t ↔ 𝔄.val g s = 𝔄.val g t
      rw [hval s (by simp [Atom.terms]), hval t (by simp [Atom.terms])]
    | ord o s t =>
      show 𝔅.ord o (𝔅.val g s) (𝔅.val g t) ↔ 𝔄.ord o (𝔄.val g s) (𝔄.val g t)
      rw [hval s (by simp [Atom.terms]), hval t (by simp [Atom.terms]), hord]
    | rel P ts =>
      have hts : ∀ t ∈ ts, 𝔅.val g t = 𝔄.val g t := hval
      show 𝔅.rel P (ts.map (𝔅.val g)) ↔ 𝔄.rel P (ts.map (𝔄.val g))
      rw [List.map_congr_left hts, hrel]
  | neg φ ih => exact fun h g => not_congr (ih h g)
  | and φ ψ ihφ ihψ =>
    exact fun h g => and_congr
      (ihφ (fun k ⟨a, ha, hk⟩ => h k ⟨a, Or.inl ha, hk⟩) g)
      (ihψ (fun k ⟨a, ha, hk⟩ => h k ⟨a, Or.inr ha, hk⟩) g)
  | or φ ψ ihφ ihψ =>
    exact fun h g => or_congr
      (ihφ (fun k ⟨a, ha, hk⟩ => h k ⟨a, Or.inl ha, hk⟩) g)
      (ihψ (fun k ⟨a, ha, hk⟩ => h k ⟨a, Or.inr ha, hk⟩) g)
  | ex v φ ih => exact fun h g => exists_congr fun a => ih h _
  | all v φ ih => exact fun h g => forall_congr' fun a => ih h _
  | exGe n v φ ih =>
    exact fun h g => exists_congr fun s => and_congr Iff.rfl (forall₂_congr fun a _ => ih h _)

/-- Not in the paper: what "fresh" is used for. Constants `c ≠ d` that do not occur in `φ`
can name any two elements `a, b`: reinterpreting them does not change the truth of `φ`, for
any choice of the order.

Paper uses: none -/
theorem NonInvariance.fresh_constants {ν κ A : Type} (φ : Formula ν κ) (c d : κ)
    (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) (𝔄 : Struct ν κ A) (a b : A) :
    ∃ 𝔅 : Struct ν κ A, 𝔅.const c = a ∧ 𝔅.const d = b ∧
      ∀ (le : A → A → Prop) (g : Var → A),
        (expand 𝔅 le).Sat g φ ↔ (expand 𝔄 le).Sat g φ := by
  classical
  let 𝔅 : Struct ν κ A :=
    { rel := 𝔄.rel, const := Function.update (Function.update 𝔄.const c a) d b, ord := 𝔄.ord }
  refine ⟨𝔅, ?_, ?_, fun le g => ?_⟩
  · show Function.update (Function.update 𝔄.const c a) d b c = a
    rw [Function.update_of_ne hcd, Function.update_self]
  · show Function.update (Function.update 𝔄.const c a) d b d = b
    rw [Function.update_self]
  · refine NonInvariance.sat_congr_consts (expand 𝔄 le) (expand 𝔅 le) rfl rfl φ
      (fun k hk => ?_) g
    have hkc : k ≠ c := fun h => hc (h ▸ hk)
    have hkd : k ≠ d := fun h => hd (h ▸ hk)
    show Function.update (Function.update 𝔄.const c a) d b k = 𝔄.const k
    rw [Function.update_of_ne hkd, Function.update_of_ne hkc]

/-- Not in the paper: the truth of a sentence does not depend on the assignment, so a
sentence that holds under one assignment holds in the structure.

Paper uses: none -/
theorem NonInvariance.models_of_sat {ν κ A : Type} {φ : Formula ν κ} (hφ : φ.IsSentence)
    (𝔄 : Struct ν κ A) {g : Var → A} (h : 𝔄.Sat g φ) : 𝔄.Models φ := by
  intro g'
  refine (FormulaFacts.sat_congr_asg 𝔄 φ g g' fun v hv => ?_).mp h
  rw [hφ] at hv
  exact absurd hv (Set.notMem_empty v)

/-- Paper: "In every ordered structure with S(c, d), the formulæ θ_⪯ and θ_S define ⪯^{cd} and
S^{cd}."

Paper uses: Lax238815.SwapDefinable.swap_definable -/
theorem NonInvariance.step1 {ν κ : Type} (c d : κ) :
    ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A),
      Ordered {OrdSym.le 1, OrdSym.succ 1} 𝔄 →
      𝔄.ord (.succ 1) (𝔄.const c) (𝔄.const d) →
      ∀ a b : A,
        (𝔄.Sat (asg a b) (thetaLe c d Term.x Term.y) ↔
          swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) a b) ∧
        (𝔄.Sat (asg a b) (thetaS c d Term.x Term.y) ↔
          succOf (swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d)) a b) := by
  exact fun A _ _ 𝔄 => Lax238815.SwapDefinable.swap_definable 𝔄 c d

/-- Paper: "By Observation 4.2, φ is thus order-successor-invariant if and only if
ψ_φ := S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S] is not finitely satisfiable."
Observation 4.2 for `φ`: it is invariant if and only if every swap of two neighbours of a
linear order preserves its truth.

Paper uses: Lax238815.AdjacentSwap.adjacent_swap -/
theorem NonInvariance.step2 {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ν κ))) :
    Invariant φ ↔
      ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (le : A → A → Prop)
        (a b : A), IsLinOrd le → succOf le a b →
          (expand 𝔄 le).Models φ → (expand 𝔄 (swapped le a b)).Models φ := by
  exact Lax238815.AdjacentSwap.adjacent_swap φ hφ

/--
---
conclusion: Lax238815.NonInvariance.non_invariance
assumptions:
  - Lax238815.SwapDefinable.swap_definable
  - Lax238815.AdjacentSwap.adjacent_swap
---
In an ordered structure with `S(c, d)` the formulas `θ_⪯`, `θ_S` define the swapped order and
its successor, so there `φ[⪯/θ_⪯, S/θ_S]` holds if and only if `φ` holds after the swap of
`c` and `d`. By Observation 4.2, `φ` is invariant if and only if no swap of two neighbours
makes it false, that is, if and only if `ψ_φ` has no finite ordered model.
-/
theorem NonInvariance {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ν κ)))
    (c d : κ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ) := by
  -- paper: "Let φ ∈ FO²[{⪯, S}], and let c, d be fresh constants."
  -- these are the binders `φ`, `hφ`, `c`, `d`, `hcd`, `hc`, `hd` of the statement
  -- paper: "In every ordered structure with S(c, d), the formulæ θ_⪯ and θ_S define
  -- ⪯^{cd} and S^{cd}."
  have hdef : ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A),
      Ordered {OrdSym.le 1, OrdSym.succ 1} 𝔄 →
      𝔄.ord (.succ 1) (𝔄.const c) (𝔄.const d) →
      ∀ a b : A,
        (𝔄.Sat (asg a b) (thetaLe c d Term.x Term.y) ↔
          swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) a b) ∧
        (𝔄.Sat (asg a b) (thetaS c d Term.x Term.y) ↔
          succOf (swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d)) a b) :=
    Lax238815Proofs.NonInvariance.step1 c d
  -- not in the paper: hence, if `c, d` name two neighbours of a linear order `⪯` on `𝔄`,
  -- then `φ[⪯/θ_⪯, S/θ_S]` holds in `(𝔄, ⪯, S)` iff `φ` holds in `(𝔄, ⪯^{cd}, S^{cd})`
  have hrepl : ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (le : A → A → Prop),
      IsLinOrd le → succOf le (𝔄.const c) (𝔄.const d) →
      ∀ g : Var → A, (expand 𝔄 le).Sat g (replace c d φ) ↔
        (expand 𝔄 (swapped le (𝔄.const c) (𝔄.const d))).Sat g φ :=
    fun A _ _ 𝔄 le hle hS => NonInvariance.replace_sat φ c d 𝔄 le
      (hdef A (expand 𝔄 le) (NonInvariance.expand_ordered 𝔄 hle) hS)
  -- paper: "By Observation 4.2, φ is thus order-successor-invariant if and only if
  -- ψ_φ := S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S] is not finitely satisfiable."
  -- by the definition of `ψ_φ`, it holds iff `S(c, d)` and `φ` hold and `φ[⪯/θ_⪯, S/θ_S]`
  -- fails
  have hpsi : ∀ {A : Type} (𝔄 : Struct ν κ A) (g : Var → A),
      𝔄.Sat g (psi c d φ) ↔
        (𝔄.ord (.succ 1) (𝔄.const c) (𝔄.const d) ∧ 𝔄.Sat g φ ∧
          ¬ 𝔄.Sat g (replace c d φ)) :=
    fun _ _ => Iff.rfl
  have hobs := Lax238815Proofs.NonInvariance.step2 φ hφ
  rw [hobs]
  constructor
  · -- not in the paper: the two directions are left unsaid. From left to right: a finite
    -- ordered model of `ψ_φ` is of the form `(𝔄, ⪯, S)`, its constants `c, d` name two
    -- neighbours, `φ` holds in it, and `φ` fails in `(𝔄, ⪯^{cd}, S^{cd})`
    intro hswap hsat
    obtain ⟨A, _, _, 𝔄, hord, hmod⟩ := hsat
    -- the domain is non-empty, so there is an assignment
    have g : Var → A := fun _ => Classical.arbitrary A
    have hlin : IsLinOrd (𝔄.ord (.le 1)) := hord.1 1 (Set.mem_insert _ _)
    have hself : expand 𝔄 (𝔄.ord (.le 1)) = 𝔄 := NonInvariance.expand_self 𝔄 hord
    have hmod' : (expand 𝔄 (𝔄.ord (.le 1))).Models (psi c d φ) := by
      rw [hself]
      exact hmod
    have hg := (hpsi (expand 𝔄 (𝔄.ord (.le 1))) g).mp (hmod' g)
    have hS : succOf (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) := hg.1
    have hmodφ : (expand 𝔄 (𝔄.ord (.le 1))).Models φ :=
      fun g' => ((hpsi _ g').mp (hmod' g')).2.1
    have hsw : (expand 𝔄 (swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d))).Models φ :=
      hswap A 𝔄 (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) hlin hS hmodφ
    exact hg.2.2 ((hrepl A 𝔄 (𝔄.ord (.le 1)) hlin hS g).mpr (hsw g))
  · -- not in the paper: from right to left, by contraposition: if `φ` holds in `(𝔄, ⪯, S)`
    -- and fails in `(𝔄, ⪯^{ab}, S^{ab})` for neighbours `a, b`, then `(𝔄, ⪯, S)` with the
    -- fresh constants `c, d` naming `a, b` is a finite ordered model of `ψ_φ`
    intro hunsat A _ _ 𝔄 le a b hle hab hmod
    by_contra hnot
    obtain ⟨𝔅, hca, hdb, hfresh⟩ := NonInvariance.fresh_constants φ c d hcd hc hd 𝔄 a b
    have hS : succOf le (𝔅.const c) (𝔅.const d) := by
      rw [hca, hdb]
      exact hab
    have hord : Ordered {OrdSym.le 1, OrdSym.succ 1} (expand 𝔅 le) :=
      NonInvariance.expand_ordered 𝔅 hle
    have hsw := hrepl A 𝔅 le hle hS
    rw [hca, hdb] at hsw
    have hmod𝔅 : (expand 𝔅 le).Models (psi c d φ) := by
      intro g
      refine (hpsi (expand 𝔅 le) g).mpr ⟨hS, (hfresh le g).mpr (hmod g), fun hr => hnot ?_⟩
      have hg : (expand 𝔄 (swapped le a b)).Sat g φ :=
        (hfresh (swapped le a b) g).mp ((hsw g).mp hr)
      exact NonInvariance.models_of_sat hφ.1 (expand 𝔄 (swapped le a b)) hg
    exact hunsat ⟨A, inferInstance, inferInstance, expand 𝔅 le, hord, hmod𝔅⟩

end Lax238815Proofs
