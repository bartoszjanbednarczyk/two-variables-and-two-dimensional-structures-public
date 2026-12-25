import Mathlib.Tactic
import Lax238815.Regrouping
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# From the output of Step 4 to Scott normal form

The last three sentences of Step 4 of the reduction to Scott normal form, which the paper
states in the running text of Appendix A without a proof. The faithful output of the
quantifier elimination is renamed and regrouped into `∀x∀y χ ∧ ⋀ᵢ ∀x∃y ηᵢ` with `χ` and the
`ηᵢ` quantifier-free. Over domains with at least two elements, every `∀x∃y ηᵢ` is replaced by
the equivalent `∀x∃y (x ≠ y ∧ (ηᵢ(x, x) ∨ ηᵢ(x, y)))`, and the conjunct `∀x∃y (x ≠ y ∧ ⊤)` is
added. The result is in Scott normal form and has no one-element models, and no step changes
the models with at least two elements, so Step 4 as a whole is faithful.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.FaithfulSteps Lax238815.QuantifierElimination
open Lax238815.Regrouping

variable {ν κ μ : Type}

/-- Exchanging the two variables adds no quantifier. -/
theorem Regrouping.swap_quantifierFree (ξ : Formula μ κ) (h : ξ.QuantifierFree) :
    (swap ξ).QuantifierFree := by
  induction ξ with
  | verum => trivial
  | atom a => trivial
  | neg _ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ _ => exact h.elim
  | all _ _ _ => exact h.elim
  | exGe _ _ _ _ => exact h.elim

/-- Renaming adds no quantifier. -/
theorem Regrouping.rename_quantifierFree (v : Var) (ξ : Formula μ κ) (h : ξ.QuantifierFree) :
    (rename v ξ).QuantifierFree := by
  cases v with
  | x => exact swap_quantifierFree ξ h
  | y => exact h

/-- A run ends in a quantifier-free formula, and every `η` of a sentence set aside is
quantifier-free. -/
theorem Regrouping.run_quantifierFree (ψ φ₀ : Formula (Name ν κ) κ)
    (l : List (Var × Formula (Name ν κ) κ)) (hrun : Run ψ φ₀ l) :
    φ₀.QuantifierFree ∧ ∀ p ∈ l, p.2.QuantifierFree := by
  induction hrun with
  | done ψ h => exact ⟨h, fun p hp => (List.not_mem_nil hp).elim⟩
  | step _ _ φ₀ v η l hη _ _ ih =>
    refine ⟨ih.1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hη
    · exact ih.2 p hp

/-- The universal half `η → P_θ(u)`, renamed, is quantifier-free if `η` is. -/
theorem Regrouping.univHalf_quantifierFree (p : Var × Formula (Name ν κ) κ)
    (h : p.2.QuantifierFree) : (univHalf p).QuantifierFree :=
  rename_quantifierFree p.1 _ ⟨h, trivial⟩

/-- The existential half `P_θ(u) → η`, renamed, is quantifier-free if `η` is. -/
theorem Regrouping.exHalf_quantifierFree (p : Var × Formula (Name ν κ) κ)
    (h : p.2.QuantifierFree) : (exHalf p).QuantifierFree :=
  rename_quantifierFree p.1 _ ⟨trivial, h⟩

/-- Paper: "… with χ and η_i quantifier-free."
Paper uses: none -/
theorem Regrouping.step1 (φ : Formula ν κ) (φ₀ : Formula (Name ν κ) κ)
    (l : List (Var × Formula (Name ν κ) κ)) (hrun : Run (start φ) φ₀ l) :
    (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree := by
  have h := run_quantifierFree (start φ) φ₀ l hrun
  refine ⟨?_, fun p hp => exHalf_quantifierFree p (h.2 p hp)⟩
  apply FormulaFacts.quantifierFree_bigAnd
  intro ψ hψ
  rcases List.mem_cons.mp hψ with rfl | hψ
  · exact h.1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hψ
    exact univHalf_quantifierFree p (h.2 p hp)

/--
---
conclusion: Lax238815.Regrouping.regrouped_quantifier_free
---
The paper states this without proof.
The evident argument: `χ` and the `ηᵢ` are built from `φ₀` and from the halves of the
sentences set aside by renaming and conjunction.
-/
theorem Regrouping.regrouped_quantifier_free (O : Set OrdSym)
    (φ : Formula ν κ) (_hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (_hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree := by
  -- paper: "… with χ and η_i quantifier-free."
  exact Lax238815Proofs.Regrouping.step1 φ φ₀ l hrun

/-- Changing the value of the other variable and then exchanging the variables is exchanging
the variables and then changing the value of the variable. -/
theorem Regrouping.update_comp_other {A : Type} (g : Var → A) (v : Var) (a : A) :
    Function.update g (other v) a ∘ other = Function.update (g ∘ other) v a := by
  funext w
  cases v <;> cases w <;> simp [other, Function.update]

/-- Setting `y` to `b` and then `x` to `a` gives the assignment `x ↦ a, y ↦ b`. -/
theorem Regrouping.update_yx {A : Type} (g : Var → A) (a b : A) :
    Function.update (Function.update g .y b) .x a = asg a b := by
  funext w
  cases w <;> simp [asg, Function.update]

/-- The value of a term with the variables exchanged. -/
theorem Regrouping.val_swapTerm {A : Type} (𝔄 : Struct μ κ A) (g : Var → A) (t : Term κ) :
    𝔄.val g (swapTerm t) = 𝔄.val (g ∘ other) t := by
  cases t with
  | var v => cases v <;> rfl
  | const c => rfl

/-- A formula with the variables exchanged holds under `g` if and only if the formula holds
under `g` with the variables exchanged. -/
theorem Regrouping.sat_swap {A : Type} (𝔄 : Struct μ κ A) (ξ : Formula μ κ) :
    ∀ g : Var → A, 𝔄.Sat g (swap ξ) ↔ 𝔄.Sat (g ∘ other) ξ := by
  induction ξ with
  | verum => intro g; rfl
  | atom a =>
    intro g
    cases a with
    | eq s t => simp only [swap, swapAtom, Struct.Sat, Struct.HoldsAtom, val_swapTerm]
    | ord o s t => simp only [swap, swapAtom, Struct.Sat, Struct.HoldsAtom, val_swapTerm]
    | rel P ts =>
      simp only [swap, swapAtom, Struct.Sat, Struct.HoldsAtom, List.map_map]
      have : 𝔄.val g ∘ swapTerm = 𝔄.val (g ∘ other) := funext fun t => val_swapTerm 𝔄 g t
      rw [this]
  | neg φ ih => intro g; simp only [swap, Struct.Sat, ih]
  | and φ ψ ih₁ ih₂ => intro g; simp only [swap, Struct.Sat, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => intro g; simp only [swap, Struct.Sat, ih₁, ih₂]
  | ex v φ ih => intro g; simp only [swap, Struct.Sat, ih, update_comp_other]
  | all v φ ih => intro g; simp only [swap, Struct.Sat, ih, update_comp_other]
  | exGe n v φ ih => intro g; simp only [swap, Struct.Sat, ih, update_comp_other]

/-- `∀x∀y ξ` holds if and only if `ξ` holds under all assignments. -/
theorem Regrouping.models_all_all_xy {A : Type} (𝔄 : Struct μ κ A) (ξ : Formula μ κ) :
    𝔄.Models (.all .x (.all .y ξ)) ↔ ∀ a b, 𝔄.Sat (asg a b) ξ := by
  simp only [Struct.Models, Struct.Sat, FormulaFacts.update_update]
  exact ⟨fun h a b => h (asg a b) a b, fun h _ a b => h a b⟩

/-- `∀y∀x ξ` holds if and only if `ξ` holds under all assignments. -/
theorem Regrouping.models_all_all_yx {A : Type} (𝔄 : Struct μ κ A) (ξ : Formula μ κ) :
    𝔄.Models (.all .y (.all .x ξ)) ↔ ∀ a b, 𝔄.Sat (asg a b) ξ := by
  simp only [Struct.Models, Struct.Sat, update_yx]
  exact ⟨fun h a b => h (asg a b) b a, fun h _ b a => h a b⟩

/-- `∀x∃y ξ` holds if and only if every `a` has a `b` with `ξ[a, b]`. -/
theorem Regrouping.models_all_ex_xy {A : Type} (𝔄 : Struct μ κ A) (ξ : Formula μ κ) :
    𝔄.Models (.all .x (.ex .y ξ)) ↔ ∀ a, ∃ b, 𝔄.Sat (asg a b) ξ := by
  simp only [Struct.Models, Struct.Sat, FormulaFacts.update_update]
  exact ⟨fun h a => h (asg a a) a, fun h _ a => h a⟩

/-- `∀y∃x ξ` holds if and only if every `b` has an `a` with `ξ[a, b]`. -/
theorem Regrouping.models_all_ex_yx {A : Type} (𝔄 : Struct μ κ A) (ξ : Formula μ κ) :
    𝔄.Models (.all .y (.ex .x ξ)) ↔ ∀ b, ∃ a, 𝔄.Sat (asg a b) ξ := by
  simp only [Struct.Models, Struct.Sat, update_yx]
  exact ⟨fun h b => h (asg b b) b, fun h _ b => h b⟩

/-- `∀u∀v ξ` and its renaming `∀x∀y ξ'` have the same models. -/
theorem Regrouping.models_all_all_rename {A : Type} (𝔄 : Struct μ κ A) (v : Var)
    (ξ : Formula μ κ) :
    𝔄.Models (.all (other v) (.all v ξ)) ↔ 𝔄.Models (.all .x (.all .y (rename v ξ))) := by
  cases v with
  | x =>
    simp only [other, rename]
    rw [models_all_all_yx, models_all_all_xy]
    simp only [sat_swap, FormulaFacts.asg_comp_other]
    exact ⟨fun h a b => h b a, fun h a b => h b a⟩
  | y => rfl

/-- `∀u∃v ξ` and its renaming `∀x∃y ξ'` have the same models. -/
theorem Regrouping.models_all_ex_rename {A : Type} (𝔄 : Struct μ κ A) (v : Var)
    (ξ : Formula μ κ) :
    𝔄.Models (.all (other v) (.ex v ξ)) ↔ 𝔄.Models (.all .x (.ex .y (rename v ξ))) := by
  cases v with
  | x =>
    simp only [other, rename]
    rw [models_all_ex_yx, models_all_ex_xy]
    simp only [sat_swap, FormulaFacts.asg_comp_other]
  | y => rfl

/-- `∀x∀y` of a conjunction holds if and only if `∀x∀y` of every conjunct does. -/
theorem Regrouping.models_all_all_bigAnd {A : Type} (𝔄 : Struct μ κ A)
    (L : List (Formula μ κ)) :
    𝔄.Models (.all .x (.all .y (Formula.bigAnd L))) ↔
      ∀ ψ ∈ L, 𝔄.Models (.all .x (.all .y ψ)) := by
  induction L with
  | nil => simp [Formula.bigAnd, Struct.Models, Struct.Sat]
  | cons φ L ih =>
    have : 𝔄.Models (.all .x (.all .y (Formula.bigAnd (φ :: L)))) ↔
        𝔄.Models (.all .x (.all .y φ)) ∧ 𝔄.Models (.all .x (.all .y (Formula.bigAnd L))) := by
      simp only [models_all_all_xy, Formula.bigAnd, Struct.Sat]
      exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩,
        fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
    rw [this, ih]
    simp

/-- Paper: "After renaming and regrouping, it reads ∀x∀y χ ∧ ⋀_{i<m} ∀x∃y η_i …"
Paper uses: none -/
theorem Regrouping.step2 {A : Type} (φ₀ : Formula (Name ν κ) κ)
    (l : List (Var × Formula (Name ν κ) κ)) (𝔄' : Struct (Name ν κ) κ A) :
    (𝔄'.Models (.all .x (.all .y φ₀)) ∧ ModelsAside 𝔄' l) ↔ 𝔄'.Models (regrouped φ₀ l) := by
  have haside : ∀ p : Var × Formula (Name ν κ) κ, 𝔄'.Models (aside p) ↔
      𝔄'.Models (.all .x (.all .y (univHalf p))) ∧
        𝔄'.Models (.all .x (.ex .y (exHalf p))) := by
    intro p
    rw [aside, FormulaFacts.models_and, models_all_all_rename, models_all_ex_rename]
    rfl
  rw [regrouped, FormulaFacts.models_and, chi, models_all_all_bigAnd, FormulaFacts.models_bigAnd]
  simp only [ModelsAside, haside, List.mem_cons, List.mem_map, forall_eq_or_imp,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, fun p hp => (h p hp).1⟩, fun p hp => (h p hp).2⟩
  · rintro ⟨⟨h0, hu⟩, he⟩
    exact ⟨h0, fun p hp => ⟨hu p hp, he p hp⟩⟩

/--
---
conclusion: Lax238815.Regrouping.regrouped_models
---
The paper states this without proof.
The evident argument: renaming the variables of a sentence set aside and collecting the
universal halves under one prefix `∀x∀y` does not change the models.
-/
theorem Regrouping.regrouped_models {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (_hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (_hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (_hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    (𝔄'.Models (.all .x (.all .y φ₀)) ∧ ModelsAside 𝔄' l) ↔ 𝔄'.Models (regrouped φ₀ l) := by
  -- paper: "After renaming and regrouping, it reads ∀x∀y χ ∧ ⋀_{i<m} ∀x∃y η_i …"
  exact Lax238815Proofs.Regrouping.step2 φ₀ l 𝔄'

/-- The value of a term with `y` replaced by `x`. -/
theorem Regrouping.val_diagTerm {A : Type} (𝔄 : Struct μ κ A) (g : Var → A) (t : Term κ) :
    𝔄.val g (diagTerm t) = 𝔄.val (Function.update g .y (g .x)) t := by
  cases t with
  | var v => cases v <;> simp [diagTerm, Struct.val, Function.update]
  | const c => rfl

/-- For a quantifier-free `η`, the formula `η(x, x)` holds under `g` if and only if `η` holds
once `y` takes the value of `x`. -/
theorem Regrouping.sat_diag {A : Type} (𝔄 : Struct μ κ A) (g : Var → A) (η : Formula μ κ)
    (hη : η.QuantifierFree) :
    𝔄.Sat g (diag η) ↔ 𝔄.Sat (Function.update g .y (g .x)) η := by
  induction η with
  | verum => rfl
  | atom a =>
    cases a with
    | eq s t => simp only [diag, diagAtom, Struct.Sat, Struct.HoldsAtom, val_diagTerm]
    | ord o s t => simp only [diag, diagAtom, Struct.Sat, Struct.HoldsAtom, val_diagTerm]
    | rel P ts =>
      simp only [diag, diagAtom, Struct.Sat, Struct.HoldsAtom, List.map_map]
      have : 𝔄.val g ∘ diagTerm = 𝔄.val (Function.update g .y (g .x)) :=
        funext fun t => val_diagTerm 𝔄 g t
      rw [this]
  | neg φ ih => simp only [diag, Struct.Sat, ih hη]
  | and φ ψ ih₁ ih₂ => simp only [diag, Struct.Sat, ih₁ hη.1, ih₂ hη.2]
  | or φ ψ ih₁ ih₂ => simp only [diag, Struct.Sat, ih₁ hη.1, ih₂ hη.2]
  | ex _ _ _ => exact hη.elim
  | all _ _ _ => exact hη.elim
  | exGe _ _ _ _ => exact hη.elim

/-- `x ≠ y ∧ (η(x, x) ∨ η(x, y))` holds at `a, b` if and only if `a ≠ b`, and `η` holds at
`a, a` or at `a, b`. -/
theorem Regrouping.sat_distinct {A : Type} (𝔄 : Struct μ κ A) (η : Formula μ κ)
    (hη : η.QuantifierFree) (a b : A) :
    𝔄.Sat (asg a b) (.and (.neg (Formula.eq Term.x Term.y)) (distinct η)) ↔
      a ≠ b ∧ (𝔄.Sat (asg a a) η ∨ 𝔄.Sat (asg a b) η) := by
  have hd : Function.update (asg a b) Var.y (asg a b Var.x) = asg a a := by
    funext w
    cases w <;> simp [asg, Function.update]
  simp only [distinct, Struct.Sat, sat_diag 𝔄 _ η hη, hd]
  rfl

/-- Paper: "Over domains with at least two elements, ∀x∃y η_i is equivalent to
∀x∃y (x ≠ y ∧ χ_i) for χ_i := η_i(x, x) ∨ η_i(x, y)."
Paper uses: none -/
theorem Regrouping.step3 {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (𝔄 : Struct μ κ A)
    (η : Formula μ κ) (hη : η.QuantifierFree) :
    𝔄.Models (.all .x (.ex .y η)) ↔
      𝔄.Models (.all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (distinct η)))) := by
  have hnt : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp h2
  rw [models_all_ex_xy, models_all_ex_xy]
  simp only [sat_distinct 𝔄 η hη]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h a
    by_cases hab : a = b
    · obtain ⟨c, hc⟩ := exists_ne a
      exact ⟨c, hc.symm, Or.inl (hab ▸ hb)⟩
    · exact ⟨b, hab, Or.inr hb⟩
  · intro h a
    obtain ⟨b, -, hb | hb⟩ := h a
    · exact ⟨a, hb⟩
    · exact ⟨b, hb⟩

/--
---
conclusion: Lax238815.Regrouping.two_elements
---
The paper states this without proof.
The evident argument: a witness `y = x` of `η` is traded for the disjunct `η(x, x)` and any
second element.
-/
theorem Regrouping.two_elements {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (𝔄 : Struct μ κ A)
    (η : Formula μ κ) (hη : η.QuantifierFree) :
    𝔄.Models (.all .x (.ex .y η)) ↔
      𝔄.Models (.all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (distinct η)))) := by
  -- paper: "Over domains with at least two elements, ∀x∃y η_i is equivalent to
  -- ∀x∃y (x ≠ y ∧ χ_i) for χ_i := η_i(x, x) ∨ η_i(x, y)."
  exact Lax238815Proofs.Regrouping.step3 h2 𝔄 η hη

/-- `η(x, x)` is quantifier-free if `η` is. -/
theorem Regrouping.diag_quantifierFree (ξ : Formula μ κ) (h : ξ.QuantifierFree) :
    (diag ξ).QuantifierFree := by
  induction ξ with
  | verum => trivial
  | atom a => trivial
  | neg _ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ _ => exact h.elim
  | all _ _ _ => exact h.elim
  | exGe _ _ _ _ => exact h.elim

/-- A quantifier-free formula has no counting quantifier. -/
theorem Regrouping.quantifierFree_countingFree (ξ : Formula μ κ) (h : ξ.QuantifierFree) :
    ξ.CountingFree := by
  induction ξ with
  | verum => trivial
  | atom a => trivial
  | neg _ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ _ => exact h.elim
  | all _ _ _ => exact h.elim
  | exGe _ _ _ _ => exact h.elim

/-- A conjunction of sentences is a sentence. -/
theorem Regrouping.bigAnd_freeVars (L : List (Formula μ κ))
    (h : ∀ ψ ∈ L, ψ.freeVars = ∅) : (Formula.bigAnd L).freeVars = ∅ := by
  induction L with
  | nil => rfl
  | cons φ L ih =>
    have h1 : φ.freeVars = ∅ := h φ (List.mem_cons_self ..)
    have h2 : (Formula.bigAnd L).freeVars = ∅ :=
      ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    simp only [Formula.bigAnd, Formula.freeVars, h1, h2, Set.union_self]

/-- No variable is left once `y` and `x` are removed. -/
theorem Regrouping.diff_xy_empty (s : Set Var) : (s \ {Var.y}) \ {Var.x} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro v hv
  cases v with
  | x => exact hv.2 rfl
  | y => exact hv.1.2 rfl

/-- The atom has its distinguished symbol in `O`, no constant, and, if it is a predicate
applied to terms, one or two of them. -/
def Regrouping.AtomOK (O : Set OrdSym) (a : Atom μ κ) : Prop :=
  (∀ o s t, a = .ord o s t → o ∈ O) ∧ a.consts = ∅ ∧
    ∀ P ts, a = .rel P ts → ts.length = 1 ∨ ts.length = 2

/-- All atoms of the formula have their distinguished symbols in `O`, no constants, and
predicates applied to one or two terms. -/
def Regrouping.AtomsOK (O : Set OrdSym) (ψ : Formula μ κ) : Prop :=
  ∀ a ∈ ψ.atoms, Regrouping.AtomOK O a

/-- The atoms of a conjunction are those of the conjuncts. -/
theorem Regrouping.atomsOK_and (O : Set OrdSym) (φ ψ : Formula μ κ) :
    AtomsOK O (.and φ ψ) ↔ AtomsOK O φ ∧ AtomsOK O ψ :=
  ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- The atoms of a disjunction are those of the disjuncts. -/
theorem Regrouping.atomsOK_or (O : Set OrdSym) (φ ψ : Formula μ κ) :
    AtomsOK O (.or φ ψ) ↔ AtomsOK O φ ∧ AtomsOK O ψ :=
  ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- The atoms of a conjunction of a list are those of its members. -/
theorem Regrouping.atomsOK_bigAnd (O : Set OrdSym) (L : List (Formula μ κ))
    (h : ∀ ψ ∈ L, AtomsOK O ψ) : AtomsOK O (Formula.bigAnd L) := by
  induction L with
  | nil => intro a ha; exact ha.elim
  | cons φ L ih =>
    exact (atomsOK_and O φ _).mpr
      ⟨h φ (List.mem_cons_self ..), ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

/-- Exchanging the variables of a term keeps its constants. -/
theorem Regrouping.term_consts_swap (t : Term κ) : (swapTerm t).consts = t.consts := by
  cases t <;> rfl

/-- Exchanging the variables of an atom keeps its symbol, its constants and its arity. -/
theorem Regrouping.atomOK_swapAtom (O : Set OrdSym) (a : Atom μ κ) (h : AtomOK O a) :
    AtomOK O (swapAtom a) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : (swapAtom a).consts = ∅ := by
    rw [← h2]
    cases a with
    | eq s t => simp [swapAtom, Atom.consts, Atom.terms, term_consts_swap]
    | ord o s t => simp [swapAtom, Atom.consts, Atom.terms, term_consts_swap]
    | rel P ts => simp [swapAtom, Atom.consts, Atom.terms, term_consts_swap]
  cases a with
  | eq s t => exact ⟨fun _ _ _ h => (by cases h), hc, fun _ _ h => (by cases h)⟩
  | ord o s t =>
    refine ⟨fun o' s' t' h => ?_, hc, fun _ _ h => (by cases h)⟩
    cases h
    exact h1 o s t rfl
  | rel P ts =>
    refine ⟨fun _ _ _ h => (by cases h), hc, fun P' ts' h => ?_⟩
    cases h
    simpa using h3 P ts rfl

/-- Exchanging the variables of a formula keeps the symbols, constants and arities. -/
theorem Regrouping.atomsOK_swap (O : Set OrdSym) (ξ : Formula μ κ) (h : AtomsOK O ξ) :
    AtomsOK O (swap ξ) := by
  induction ξ with
  | verum => exact h
  | atom a =>
    intro b hb
    cases hb
    exact atomOK_swapAtom O a (h a rfl)
  | neg _ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    have h' := (atomsOK_and O _ _).mp h
    exact (atomsOK_and O _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | or φ ψ ih₁ ih₂ =>
    have h' := (atomsOK_or O _ _).mp h
    exact (atomsOK_or O _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | ex _ _ ih => exact ih h
  | all _ _ ih => exact ih h
  | exGe _ _ _ ih => exact ih h

/-- Renaming keeps the symbols, constants and arities. -/
theorem Regrouping.atomsOK_rename (O : Set OrdSym) (v : Var) (ξ : Formula μ κ)
    (h : AtomsOK O ξ) : AtomsOK O (rename v ξ) := by
  cases v with
  | x => exact atomsOK_swap O ξ h
  | y => exact h

/-- Replacing `y` by `x` in a term keeps its constants. -/
theorem Regrouping.term_consts_diag (t : Term κ) : (diagTerm t).consts = t.consts := by
  cases t <;> rfl

/-- Replacing `y` by `x` in an atom keeps its symbol, its constants and its arity. -/
theorem Regrouping.atomOK_diagAtom (O : Set OrdSym) (a : Atom μ κ) (h : AtomOK O a) :
    AtomOK O (diagAtom a) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : (diagAtom a).consts = ∅ := by
    rw [← h2]
    cases a with
    | eq s t => simp [diagAtom, Atom.consts, Atom.terms, term_consts_diag]
    | ord o s t => simp [diagAtom, Atom.consts, Atom.terms, term_consts_diag]
    | rel P ts => simp [diagAtom, Atom.consts, Atom.terms, term_consts_diag]
  cases a with
  | eq s t => exact ⟨fun _ _ _ h => (by cases h), hc, fun _ _ h => (by cases h)⟩
  | ord o s t =>
    refine ⟨fun o' s' t' h => ?_, hc, fun _ _ h => (by cases h)⟩
    cases h
    exact h1 o s t rfl
  | rel P ts =>
    refine ⟨fun _ _ _ h => (by cases h), hc, fun P' ts' h => ?_⟩
    cases h
    simpa using h3 P ts rfl

/-- Replacing `y` by `x` in a formula keeps the symbols, constants and arities. -/
theorem Regrouping.atomsOK_diag (O : Set OrdSym) (ξ : Formula μ κ) (h : AtomsOK O ξ) :
    AtomsOK O (diag ξ) := by
  induction ξ with
  | verum => exact h
  | atom a =>
    intro b hb
    cases hb
    exact atomOK_diagAtom O a (h a rfl)
  | neg _ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    have h' := (atomsOK_and O _ _).mp h
    exact (atomsOK_and O _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | or φ ψ ih₁ ih₂ =>
    have h' := (atomsOK_or O _ _).mp h
    exact (atomsOK_or O _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | ex _ _ _ => exact h
  | all _ _ _ => exact h
  | exGe _ _ _ _ => exact h

/-- The atom `P_θ(u)` has a unary predicate and no constant. -/
theorem Regrouping.atomsOK_fresh (O : Set OrdSym) (v : Var) (η : Formula (Name ν κ) κ) :
    AtomsOK O (fresh v η) := by
  intro a ha
  cases ha
  refine ⟨fun _ _ _ h => (by cases h), ?_, fun P ts h => ?_⟩
  · simp [Atom.consts, Atom.terms, Term.consts]
  · cases h
    exact Or.inl rfl

/-- The atom `x = y` has no distinguished symbol, constant or predicate. -/
theorem Regrouping.atomsOK_eq (O : Set OrdSym) :
    AtomsOK O (Formula.eq (ν := μ) (κ := κ) Term.x Term.y) := by
  intro a ha
  cases ha
  refine ⟨fun _ _ _ h => (by cases h), ?_, fun _ _ h => (by cases h)⟩
  simp [Atom.consts, Atom.terms, Term.consts, Term.x, Term.y]

/-- One replacement of `θ = ∃v η` by `P_θ(u)` keeps the symbols, constants and arities, and
`η` has them as well. -/
theorem Regrouping.atomsOK_replace (O : Set OrdSym) (v : Var) (η ψ ψ' : Formula (Name ν κ) κ)
    (hrep : Replace (.ex v η) (fresh v η) ψ ψ') (h : AtomsOK O ψ) :
    AtomsOK O ψ' ∧ AtomsOK O η := by
  induction hrep with
  | here => exact ⟨atomsOK_fresh O v η, h⟩
  | neg _ _ _ ih => exact ih h
  | andLeft _ _ _ _ ih =>
    have h' := (atomsOK_and O _ _).mp h
    exact ⟨(atomsOK_and O _ _).mpr ⟨(ih h'.1).1, h'.2⟩, (ih h'.1).2⟩
  | andRight _ _ _ _ ih =>
    have h' := (atomsOK_and O _ _).mp h
    exact ⟨(atomsOK_and O _ _).mpr ⟨h'.1, (ih h'.2).1⟩, (ih h'.2).2⟩
  | orLeft _ _ _ _ ih =>
    have h' := (atomsOK_or O _ _).mp h
    exact ⟨(atomsOK_or O _ _).mpr ⟨(ih h'.1).1, h'.2⟩, (ih h'.1).2⟩
  | orRight _ _ _ _ ih =>
    have h' := (atomsOK_or O _ _).mp h
    exact ⟨(atomsOK_or O _ _).mpr ⟨h'.1, (ih h'.2).1⟩, (ih h'.2).2⟩
  | ex _ _ _ _ ih => exact ih h

/-- A run keeps the symbols, constants and arities, in its last formula and in every `η` of
a sentence set aside. -/
theorem Regrouping.atomsOK_run (O : Set OrdSym) (ψ φ₀ : Formula (Name ν κ) κ)
    (l : List (Var × Formula (Name ν κ) κ)) (hrun : Run ψ φ₀ l) (h : AtomsOK O ψ) :
    AtomsOK O φ₀ ∧ ∀ p ∈ l, AtomsOK O p.2 := by
  induction hrun with
  | done ψ _ => exact ⟨h, fun p hp => (List.not_mem_nil hp).elim⟩
  | step ψ ψ' φ₀ v η l _ hrep _ ih =>
    have h' := atomsOK_replace O v η ψ ψ' hrep h
    refine ⟨(ih h'.1).1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h'.2
    · exact (ih h'.1).2 p hp

/-- Every atom of the input over the names of Step 4 is an atom of the input. -/
theorem Regrouping.mem_atoms_start (φ : Formula ν κ) :
    ∀ a ∈ (start (κ := κ) φ).atoms, ∃ a' ∈ φ.atoms, a = oldAtom a' := by
  induction φ with
  | verum => intro a ha; exact ha.elim
  | atom b => intro a ha; cases ha; exact ⟨b, rfl, rfl⟩
  | neg _ ih => exact ih
  | and φ ψ ih₁ ih₂ =>
    intro a ha
    rcases ha with ha | ha
    · obtain ⟨a', h, e⟩ := ih₁ a ha
      exact ⟨a', Or.inl h, e⟩
    · obtain ⟨a', h, e⟩ := ih₂ a ha
      exact ⟨a', Or.inr h, e⟩
  | or φ ψ ih₁ ih₂ =>
    intro a ha
    rcases ha with ha | ha
    · obtain ⟨a', h, e⟩ := ih₁ a ha
      exact ⟨a', Or.inl h, e⟩
    · obtain ⟨a', h, e⟩ := ih₂ a ha
      exact ⟨a', Or.inr h, e⟩
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih
  | exGe _ _ _ ih => exact ih

/-- The input of Step 4 has its distinguished symbols in `O`, no constants, and predicates
of arity `1` or `2`. -/
theorem Regrouping.atomsOK_start (O : Set OrdSym) (φ : Formula ν κ) (hO : φ.ordSyms ⊆ O)
    (hub : φ.UnaryBinary) : AtomsOK O (start (κ := κ) φ) := by
  intro a ha
  obtain ⟨a', ha', rfl⟩ := mem_atoms_start φ a ha
  have hc : a'.consts = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro c hc
    have : c ∈ φ.consts := ⟨a', ha', hc⟩
    rw [hub.1] at this
    exact this
  cases a' with
  | eq s t => exact ⟨fun _ _ _ h => (by cases h), hc, fun _ _ h => (by cases h)⟩
  | ord o s t =>
    refine ⟨fun o' s' t' h => ?_, hc, fun _ _ h => (by cases h)⟩
    cases h
    exact hO ⟨s, t, ha'⟩
  | rel P ts =>
    refine ⟨fun _ _ _ h => (by cases h), hc, fun P' ts' h => ?_⟩
    cases h
    exact hub.2 (P, ts.length) ⟨ts, ha', rfl⟩

/-- A sentence `∀x∀y χ ∧ ⋀ᵢ ∀x∃y (x ≠ y ∧ χᵢ)` with quantifier-free `χ` and `χᵢ`, whose atoms
have their distinguished symbols in `O`, no constants, and predicates applied to one or two
terms, is an `FO²[O]`-sentence without constants whose predicates have arity `1` or `2`. -/
theorem Regrouping.scott_fo2 (O : Set OrdSym) {m : ℕ} (χ : Formula μ κ)
    (χs : Fin m → Formula μ κ) (hχ : χ.QuantifierFree) (hχs : ∀ i, (χs i).QuantifierFree)
    (aχ : AtomsOK O χ) (aχs : ∀ i, AtomsOK O (χs i)) :
    scott χ χs ∈ (FO2 O : Set (Formula μ κ)) ∧ (scott χ χs).UnaryBinary := by
  have hall : AtomsOK O (scott χ χs) := by
    refine (atomsOK_and O _ _).mpr ⟨aχ, atomsOK_bigAnd O _ fun ψ hψ => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
    exact (atomsOK_and O _ _).mpr ⟨atomsOK_eq O, aχs i⟩
  have hsent : (scott χ χs).freeVars = ∅ := by
    have h1 : (Formula.all Var.x (Formula.all Var.y χ)).freeVars = ∅ := diff_xy_empty _
    have h2 : (Formula.bigAnd (List.ofFn fun i => Formula.all Var.x (Formula.ex Var.y
        (Formula.and (Formula.neg (Formula.eq Term.x Term.y)) (χs i))))).freeVars = ∅ := by
      apply bigAnd_freeVars
      intro ψ hψ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
      exact diff_xy_empty _
    simp only [scott, Formula.freeVars] at h1 h2 ⊢
    rw [h1, h2, Set.union_self]
  have hcf : (scott χ χs).CountingFree := by
    refine ⟨quantifierFree_countingFree χ hχ, (FormulaFacts.countingFree_bigAnd _).2 fun ψ hψ => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
    exact ⟨trivial, quantifierFree_countingFree _ (hχs i)⟩
  refine ⟨⟨⟨hsent, ?_⟩, hcf⟩, ?_, ?_⟩
  · rintro o ⟨s, t, h⟩
    exact (hall _ h).1 o s t rfl
  · apply Set.eq_empty_of_forall_notMem
    rintro c ⟨a, ha, hc⟩
    rw [(hall a ha).2.1] at hc
    exact hc
  · rintro ⟨P, n⟩ ⟨ts, hts, rfl⟩
    exact (hall _ hts).2.2 P ts rfl

/-- Paper: "… with χ and η_i quantifier-free."
Paper uses: Lax238815.Regrouping.regrouped_quantifier_free -/
theorem Regrouping.step8 (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree := by
  exact Lax238815.Regrouping.regrouped_quantifier_free O φ hφ hub φ₀ l hrun

/-- Paper: "Replacing the former by the latter and adding one such conjunct with χ_m := ⊤, …
yields Scott normal form."
Paper uses: none -/
theorem Regrouping.step4 (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l)
    (h1 : (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree) :
    IsNormalForm O (chi φ₀ l) (chis l) := by
  have hrun' := atomsOK_run O (start φ) φ₀ l hrun (atomsOK_start O φ hφ.1.2 hub)
  have hex : ∀ p ∈ l, AtomsOK O (exHalf p) := fun p hp =>
    atomsOK_rename O p.1 _ ((atomsOK_or O _ _).mpr ⟨atomsOK_fresh O p.1 p.2, hrun'.2 p hp⟩)
  have hχs : ∀ i, (chis l i).QuantifierFree := by
    intro i
    by_cases hi : i.val < l.length
    · simp only [chis, hi, dite_true]
      have h := h1.2 _ (List.getElem_mem hi)
      exact ⟨diag_quantifierFree _ h, h⟩
    · simp only [chis, hi, dite_false]
      trivial
  have aχ : AtomsOK O (chi φ₀ l) := by
    apply atomsOK_bigAnd
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hrun'.1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hψ
      exact atomsOK_rename O p.1 _
        ((atomsOK_or O _ _).mpr ⟨hrun'.2 p hp, atomsOK_fresh O p.1 p.2⟩)
  have aχs : ∀ i, AtomsOK O (chis l i) := by
    intro i
    by_cases hi : i.val < l.length
    · simp only [chis, hi, dite_true]
      have h := hex _ (List.getElem_mem hi)
      exact (atomsOK_or O _ _).mpr ⟨atomsOK_diag O _ h, h⟩
    · simp only [chis, hi, dite_false]
      intro a ha
      exact ha.elim
  exact ⟨h1.1, hχs, scott_fo2 O (chi φ₀ l) (chis l) h1.1 hχs aχ aχs⟩

/--
---
conclusion: Lax238815.Regrouping.yields_normal_form
assumptions:
  - Lax238815.Regrouping.regrouped_quantifier_free
---
The paper states this without proof.
The evident argument: `χ` and the `ηᵢ` are quantifier-free, hence so are the `χᵢ`, and the
result is a sentence over the symbols of the input and the fresh unary predicates.
-/
theorem Regrouping.yields_normal_form (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    IsNormalForm O (chi φ₀ l) (chis l) := by
  -- paper: "… with χ and η_i quantifier-free."
  have h1 : (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree :=
    Lax238815Proofs.Regrouping.step8 O φ hφ hub φ₀ l hrun
  -- paper: "Replacing the former by the latter and adding one such conjunct with χ_m := ⊤, …
  -- yields Scott normal form."
  exact Lax238815Proofs.Regrouping.step4 O φ hφ hub φ₀ l hrun h1

/-- Paper: "Over domains with at least two elements, ∀x∃y η_i is equivalent to
∀x∃y (x ≠ y ∧ χ_i) for χ_i := η_i(x, x) ∨ η_i(x, y)."
Paper uses: Lax238815.Regrouping.two_elements -/
theorem Regrouping.step9 {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (𝔄 : Struct μ κ A)
    (η : Formula μ κ) (hη : η.QuantifierFree) :
    𝔄.Models (.all .x (.ex .y η)) ↔
      𝔄.Models (.all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (distinct η)))) := by
  exact Lax238815.Regrouping.two_elements h2 𝔄 η hη

/-- Paper: "Replacing the former by the latter and adding one such conjunct with χ_m := ⊤ …"
Not in the paper: the added conjunct holds over domains with at least two elements.
Paper uses: none -/
theorem Regrouping.step5 {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (𝔄' : Struct (Name ν κ) κ A)
    (hequiv : ∀ p ∈ l, (𝔄'.Models (.all .x (.ex .y (exHalf p))) ↔
      𝔄'.Models (.all .x (.ex .y
        (.and (.neg (Formula.eq Term.x Term.y)) (distinct (exHalf p))))))) :
    𝔄'.Models (regrouped φ₀ l) ↔ 𝔄'.Models (scott (chi φ₀ l) (chis l)) := by
  have hnt : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp h2
  rw [regrouped, scott, FormulaFacts.models_and, FormulaFacts.models_and,
    FormulaFacts.models_bigAnd, FormulaFacts.models_bigAnd]
  refine and_congr Iff.rfl ⟨fun h ψ hψ => ?_, fun h ψ hψ => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
    by_cases hi : i.val < l.length
    · simp only [chis, hi, dite_true]
      exact (hequiv _ (List.getElem_mem hi)).mp
        (h _ (List.mem_map.mpr ⟨l[i.val], List.getElem_mem hi, rfl⟩))
    · simp only [chis, hi, dite_false]
      rw [models_all_ex_xy]
      intro a
      obtain ⟨c, hc⟩ := exists_ne a
      exact ⟨c, fun hac => hc hac.symm, trivial⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hψ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' := h _ (List.mem_ofFn.mpr ⟨⟨i, Nat.lt_succ_of_lt hi⟩, rfl⟩)
    simp only [chis, hi, dite_true] at hi'
    exact (hequiv _ (List.getElem_mem hi)).mpr hi'

/--
---
conclusion: Lax238815.Regrouping.same_models
assumptions:
  - Lax238815.Regrouping.regrouped_quantifier_free
  - Lax238815.Regrouping.two_elements
---
The `ηᵢ` are quantifier-free, so over a domain with at least two elements every conjunct
`∀x∃y ηᵢ` is equivalent to the conjunct that replaces it.
Not in the paper: the added conjunct with `⊤` holds in every such domain.
-/
theorem Regrouping.same_models {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    𝔄'.Models (regrouped φ₀ l) ↔ 𝔄'.Models (scott (chi φ₀ l) (chis l)) := by
  -- paper: "… with χ and η_i quantifier-free."
  have h1 : (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree :=
    Lax238815Proofs.Regrouping.step8 O φ hφ hub φ₀ l hrun
  -- paper: "Over domains with at least two elements, ∀x∃y η_i is equivalent to
  -- ∀x∃y (x ≠ y ∧ χ_i) for χ_i := η_i(x, x) ∨ η_i(x, y)."
  have hequiv : ∀ p ∈ l, (𝔄'.Models (.all .x (.ex .y (exHalf p))) ↔
      𝔄'.Models (.all .x (.ex .y
        (.and (.neg (Formula.eq Term.x Term.y)) (distinct (exHalf p)))))) :=
    fun p hp => Lax238815Proofs.Regrouping.step9 h2 𝔄' (exHalf p) (h1.2 p hp)
  -- paper: "Replacing the former by the latter and adding one such conjunct with χ_m := ⊤ …"
  exact Lax238815Proofs.Regrouping.step5 h2 φ₀ l 𝔄' hequiv

/-- Paper: "… adding one such conjunct with χ_m := ⊤, which rules out one-element models …"
Paper uses: none -/
theorem Regrouping.step6 {A : Type} [Finite A] (h1 : Nat.card A = 1)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (𝔄' : Struct (Name ν κ) κ A) :
    ¬ 𝔄'.Models (scott (chi φ₀ l) (chis l)) := by
  intro h
  rw [scott, FormulaFacts.models_and, FormulaFacts.models_bigAnd] at h
  have hlast := h.2 _ (List.mem_ofFn.mpr ⟨Fin.last l.length, rfl⟩)
  rw [models_all_ex_xy] at hlast
  have hne : Nonempty A := (Nat.card_pos_iff.mp (h1 ▸ Nat.one_pos)).1
  have hsub : Subsingleton A := (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨a⟩ := hne
  obtain ⟨b, hb⟩ := hlast a
  exact hb.1 (Subsingleton.elim a b)

/--
---
conclusion: Lax238815.Regrouping.no_one_element_model
---
The paper states this without proof.
The evident argument: the added conjunct `∀x∃y (x ≠ y ∧ ⊤)` asks for a second element.
-/
theorem Regrouping.no_one_element_model {A : Type} [Finite A] (h1 : Nat.card A = 1)
    (O : Set OrdSym)
    (φ : Formula ν κ) (_hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (_hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (_hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    ¬ 𝔄'.Models (scott (chi φ₀ l) (chis l)) := by
  -- paper: "… adding one such conjunct with χ_m := ⊤, which rules out one-element models …"
  exact Lax238815Proofs.Regrouping.step6 h1 φ₀ l 𝔄'

/-- Paper: "So the conjunction of ∀x∀y φ₀ and of the sentences set aside is a faithful
output."
Paper uses: Lax238815.QuantifierElimination.faithful_output -/
theorem Regrouping.step7 (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    Faithful (fun A => ModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔄' : Struct (Name ν κ) κ A, IsOutputModel O φ₀ l 𝔄') := by
  exact Lax238815.QuantifierElimination.faithful_output O φ hφ hub φ₀ l hrun

/-- Paper: "After renaming and regrouping, it reads ∀x∀y χ ∧ ⋀_{i<m} ∀x∃y η_i …"
Paper uses: Lax238815.Regrouping.regrouped_models -/
theorem Regrouping.step10 {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    (𝔄'.Models (.all .x (.all .y φ₀)) ∧ ModelsAside 𝔄' l) ↔ 𝔄'.Models (regrouped φ₀ l) := by
  exact Lax238815.Regrouping.regrouped_models O φ hφ hub φ₀ l hrun 𝔄'

/-- Paper: "Replacing the former by the latter and adding one such conjunct with χ_m := ⊤ …"
Paper uses: Lax238815.Regrouping.same_models -/
theorem Regrouping.step11 {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    𝔄'.Models (regrouped φ₀ l) ↔ 𝔄'.Models (scott (chi φ₀ l) (chis l)) := by
  exact Lax238815.Regrouping.same_models h2 O φ hφ hub φ₀ l hrun 𝔄'

/--
---
conclusion: Lax238815.Regrouping.step_four_faithful
assumptions:
  - Lax238815.QuantifierElimination.faithful_output
  - Lax238815.Regrouping.regrouped_models
  - Lax238815.Regrouping.same_models
---
The conjunction of `∀x∀y φ₀` and of the sentences set aside is a faithful output. Renaming
and regrouping does not change its models, and over a domain with at least two elements
neither does the replacement of the existential conjuncts, so the result has an ordered model
with such a domain if and only if the input has one.
-/
theorem Regrouping (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    Faithful (fun A => ModelOn O A φ)
      (fun (_ : Unit) A => ModelOn O A (scott (chi φ₀ l) (chis l))) := by
  -- paper: "So the conjunction of ∀x∀y φ₀ and of the sentences set aside is a faithful
  -- output."
  have h0 : Faithful (fun A => ModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔄' : Struct (Name ν κ) κ A, IsOutputModel O φ₀ l 𝔄') :=
    Lax238815Proofs.Regrouping.step7 O φ hφ hub φ₀ l hrun
  -- a finite set `A` with at least two elements, as in the definition of a faithful step
  intro A _ h2
  -- not in the paper: a set with at least two elements is non-empty
  have hne : Nonempty A := (Nat.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two h2)).1
  -- paper: "After renaming and regrouping, it reads ∀x∀y χ ∧ ⋀_{i<m} ∀x∃y η_i …"
  have h1 : ∀ 𝔄' : Struct (Name ν κ) κ A,
      (𝔄'.Models (.all .x (.all .y φ₀)) ∧ ModelsAside 𝔄' l) ↔ 𝔄'.Models (regrouped φ₀ l) :=
    fun 𝔄' => @Lax238815Proofs.Regrouping.step10 ν κ A _ hne O φ hφ hub φ₀ l hrun 𝔄'
  -- paper: "Over domains with at least two elements, ∀x∃y η_i is equivalent to
  -- ∀x∃y (x ≠ y ∧ χ_i) … Replacing the former by the latter and adding one such conjunct
  -- with χ_m := ⊤ …"
  have h3 : ∀ 𝔄' : Struct (Name ν κ) κ A,
      𝔄'.Models (regrouped φ₀ l) ↔ 𝔄'.Models (scott (chi φ₀ l) (chis l)) :=
    fun 𝔄' => Lax238815Proofs.Regrouping.step11 h2 O φ hφ hub φ₀ l hrun 𝔄'
  -- paper: "We show that all four steps are faithful, …"
  -- the input has an ordered model with domain `A` if and only if the faithful output has
  -- one, and the faithful output and the result have the same ordered models with domain `A`
  rw [h0 A h2]
  constructor
  · rintro ⟨_, 𝔄', hord, hmod⟩
    exact ⟨(), 𝔄', hord, (h3 𝔄').mp ((h1 𝔄').mp hmod)⟩
  · rintro ⟨_, 𝔄', hord, hmod⟩
    exact ⟨(), 𝔄', hord, (h1 𝔄').mpr ((h3 𝔄').mpr hmod)⟩

end Lax238815Proofs
