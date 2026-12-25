import Lax238815.ArityIntended
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The intended interpretation of the fresh predicates

Two remarks in Step 2 of the reduction to Scott normal form. First, an ordered model `𝔄` of
`φ` becomes an ordered model of the output once every `P_γ` is interpreted as intended.
The paper states this without proof.
The evident argument: the intended structure keeps the distinguished symbols and the
constants of `𝔄`, `φ̂` holds in it exactly when `φ` holds in `𝔄`, and `(♥)` holds since
`ρ(γ)` under `b̄` and `γ` under the values of `ρ(x)`, `ρ(y)` have the same truth value in `𝔄`.

Second, in an ordered model `𝔅` of the output, the truth of `P_γ[b̄]` does not depend on the
element of `b̄` for a variable that does not occur in `γ ∈ Γ⁺`: the paper applies `(♥)` to
the substitution `ρ` that maps both variables to the other one, `u`.
Not in the paper: `ρ(γ) = γ`, so `(♥)` says that `P_γ(x, y)` is equivalent to `P_γ(u, u)`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ArityReduction
open Lax238815.ArityIntended (intended)

variable {ν κ : Type}

/-- The value of a term in the intended structure is its value in `𝔄`. -/
theorem ArityIntended.val_intended {A : Type} (𝔄 : Struct ν κ A) (g : Var → A) (t : Term κ) :
    (intended 𝔄).val g t = 𝔄.val g t := by
  cases t <;> rfl

/-- `P_γ(s, t)` holds in the intended structure exactly when `γ` holds in `𝔄` under the
values of `s` and `t`. -/
theorem ArityIntended.sat_fresh_intended {A : Type} (𝔄 : Struct ν κ A) (g : Var → A)
    (γ : Atom ν κ) (s t : Term κ) :
    (intended 𝔄).Sat g (fresh γ s t) ↔ 𝔄.HoldsAtom (asg (𝔄.val g s) (𝔄.val g t)) γ := by
  show (∃ b₁ b₂, [(intended 𝔄).val g s, (intended 𝔄).val g t] = [b₁, b₂] ∧
    𝔄.HoldsAtom (asg b₁ b₂) γ) ↔ _
  rw [ArityIntended.val_intended, ArityIntended.val_intended]
  constructor
  · rintro ⟨b₁, b₂, hb, h⟩
    simp only [List.cons.injEq, and_true] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact h
  · intro h
    exact ⟨_, _, rfl, h⟩

/-- An atom of `φ` in the output holds in the intended structure exactly when the atom holds
in `𝔄`. -/
theorem ArityIntended.sat_hatAtom {A : Type} (𝔄 : Struct ν κ A) (g : Var → A)
    (a : Atom ν κ) : (intended 𝔄).Sat g (hatAtom a) ↔ 𝔄.HoldsAtom g a := by
  have hval : (intended 𝔄).val g = 𝔄.val g := funext (ArityIntended.val_intended 𝔄 g)
  cases a with
  | eq s t =>
    show (intended 𝔄).val g s = (intended 𝔄).val g t ↔ 𝔄.val g s = 𝔄.val g t
    rw [hval]
  | ord o s t =>
    show 𝔄.ord o ((intended 𝔄).val g s) ((intended 𝔄).val g t) ↔
      𝔄.ord o (𝔄.val g s) (𝔄.val g t)
    rw [hval]
  | rel R ts =>
    by_cases h : ts.length = 0 ∨ 3 ≤ ts.length
    · have he : hatAtom (Atom.rel R ts) = fresh (Atom.rel R ts) Term.x Term.y := if_pos h
      rw [he, ArityIntended.sat_fresh_intended]
      show 𝔄.HoldsAtom (asg (g Var.x) (g Var.y)) (Atom.rel R ts) ↔ _
      rw [FormulaFacts.asg_eta]
    · have he : hatAtom (Atom.rel R ts) = Formula.rel (Sum.inl R) ts := if_neg h
      rw [he]
      show 𝔄.rel R (ts.map ((intended 𝔄).val g)) ↔ 𝔄.rel R (ts.map (𝔄.val g))
      rw [hval]

/-- By induction on `ψ`: `ψ̂` holds in the intended structure exactly when `ψ` holds in
`𝔄`, under every assignment. -/
theorem ArityIntended.sat_hat {A : Type} (𝔄 : Struct ν κ A) (ψ : Formula ν κ) :
    ∀ g : Var → A, (intended 𝔄).Sat g (hat ψ) ↔ 𝔄.Sat g ψ := by
  induction ψ with
  | verum => exact fun _ => Iff.rfl
  | atom a => exact fun g => ArityIntended.sat_hatAtom 𝔄 g a
  | neg ψ ih => exact fun g => not_congr (ih g)
  | and ψ χ ih₁ ih₂ => exact fun g => and_congr (ih₁ g) (ih₂ g)
  | or ψ χ ih₁ ih₂ => exact fun g => or_congr (ih₁ g) (ih₂ g)
  | ex v ψ ih => exact fun g => exists_congr fun a => ih (Function.update g v a)
  | all v ψ ih => exact fun g => forall_congr' fun a => ih (Function.update g v a)
  | exGe n v ψ ih =>
    exact fun g => exists_congr fun s => and_congr Iff.rfl
      (forall_congr' fun a => forall_congr' fun _ => ih (Function.update g v a))

/-- The value of `ρ(t)` under `g` is the value of `t` under `z ↦` the value of `ρ(z)`. -/
theorem ArityIntended.val_substTerm {μ A : Type} (𝔐 : Struct μ κ A) (ρ : Var → Term κ)
    (g : Var → A) (t : Term κ) :
    𝔐.val g (substTerm ρ t) = 𝔐.val (fun z => 𝔐.val g (ρ z)) t := by
  cases t <;> rfl

/-- The atom `ρ(γ)` holds under `g` exactly when `γ` holds under `z ↦` the value of
`ρ(z)`. -/
theorem ArityIntended.holdsAtom_substAtom {μ A : Type} (𝔐 : Struct μ κ A)
    (ρ : Var → Term κ) (g : Var → A) (γ : Atom μ κ) :
    𝔐.HoldsAtom g (substAtom ρ γ) ↔ 𝔐.HoldsAtom (fun z => 𝔐.val g (ρ z)) γ := by
  cases γ with
  | eq s t =>
    show 𝔐.val g (substTerm ρ s) = 𝔐.val g (substTerm ρ t) ↔ _
    rw [ArityIntended.val_substTerm, ArityIntended.val_substTerm]
    exact Iff.rfl
  | ord o s t =>
    show 𝔐.ord o (𝔐.val g (substTerm ρ s)) (𝔐.val g (substTerm ρ t)) ↔ _
    rw [ArityIntended.val_substTerm, ArityIntended.val_substTerm]
    exact Iff.rfl
  | rel R ts =>
    show 𝔐.rel R ((ts.map (substTerm ρ)).map (𝔐.val g)) ↔
      𝔐.rel R (ts.map (𝔐.val (fun z => 𝔐.val g (ρ z))))
    have h : 𝔐.val g ∘ substTerm ρ = 𝔐.val (fun z => 𝔐.val g (ρ z)) :=
      funext (ArityIntended.val_substTerm 𝔐 ρ g)
    rw [List.map_map, h]

/-- The meaning of the sentence `(♥)` for `γ` and `ρ`. -/
theorem ArityIntended.models_heart {A : Type} (𝔐 : Struct (ν ⊕ Atom ν κ) κ A)
    (γ : Atom ν κ) (ρ : Var → Term κ) :
    𝔐.Models (heart γ ρ) ↔ ∀ g : Var → A,
      (𝔐.Sat g (fresh (substAtom ρ γ) Term.x Term.y) ↔
        𝔐.Sat g (fresh γ (ρ Var.x) (ρ Var.y))) := by
  constructor
  · intro h g
    have hg := h g (g Var.x) (g Var.y)
    have he : Function.update (Function.update g Var.x (g Var.x)) Var.y (g Var.y) = g := by
      rw [Function.update_eq_self, Function.update_eq_self]
    rw [he] at hg
    exact (FormulaFacts.sat_iff 𝔐 g _ _).1 hg
  · intro h g a b
    exact (FormulaFacts.sat_iff 𝔐 _ _ _).2 (h _)

/-- Paper: "Every ordered model of φ becomes one of the output once we interpret the
predicates P_γ as intended."
Paper uses: none -/
theorem ArityIntended.step1 {A : Type} (O : Set OrdSym) (φ : Formula ν κ) (𝔄 : Struct ν κ A)
    (hord : Ordered O 𝔄) (hmod : 𝔄.Models φ)
    (hdist : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d) :
    IsOutputModel O φ (intended 𝔄) := by
  refine ⟨hord, hdist, ?_, ?_⟩
  · intro g a b
    exact (ArityIntended.sat_hat 𝔄 φ _).2 (hmod _)
  · intro γ _ ρ _
    rw [ArityIntended.models_heart]
    intro g
    rw [ArityIntended.sat_fresh_intended, ArityIntended.sat_fresh_intended]
    show 𝔄.HoldsAtom (asg (g Var.x) (g Var.y)) (substAtom ρ γ) ↔ _
    rw [FormulaFacts.asg_eta, ArityIntended.holdsAtom_substAtom,
      FormulaFacts.asg_eta (fun z => 𝔄.val g (ρ z))]

/--
---
conclusion: Lax238815.ArityIntended.intended_model
---
The paper states this without proof.
The evident argument: the intended structure keeps the distinguished symbols and the
constants of `𝔄`; under every assignment `φ̂` holds in it exactly when `φ` holds in `𝔄`, by
induction on `φ`; and `(♥)` holds since `ρ(γ)` under `b̄` and `γ` under the values of `ρ(x)`,
`ρ(y)` have the same truth value in `𝔄`.
-/
theorem ArityIntended.intended_model {ν κ A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (_hφ : φ ∈ (C2 O : Set (Formula ν κ))) (𝔄 : Struct ν κ A)
    (hord : Ordered O 𝔄) (hmod : 𝔄.Models φ)
    (hdist : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d) :
    IsOutputModel O φ (intended 𝔄) := by
  -- paper: "Every ordered model of φ becomes one of the output once we interpret the
  -- predicates P_γ as intended."
  exact Lax238815Proofs.ArityIntended.step1 O φ 𝔄 hord hmod hdist

/-- The substitution that maps both variables to the variable `u`. -/
def ArityIntended.bothTo (u : Var) : Var → Term κ :=
  fun _ => Term.var u

/-- Paper: "apply (♥) to the substitution that maps both variables to the other one."
Paper uses: none -/
theorem ArityIntended.step2 {B : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ) (u : Var) (b₁ b₂ : B) :
    𝔅.Sat (asg b₁ b₂) (fresh (substAtom (ArityIntended.bothTo u) γ) Term.x Term.y) ↔
      𝔅.Sat (asg b₁ b₂) (fresh γ (Term.var u) (Term.var u)) := by
  have h := (ArityIntended.models_heart 𝔅 γ (ArityIntended.bothTo u)).1
    (h𝔅.heart γ hγ (ArityIntended.bothTo u) (fun _ => Or.inl ⟨u, rfl⟩)) (asg b₁ b₂)
  exact h

/-- A third variable does not exist: a variable other than `v` is the variable `u ≠ v`. -/
theorem ArityIntended.var_eq_other (w v u : Var) (huv : u ≠ v) (hwv : w ≠ v) : w = u := by
  cases w <;> cases v <;> cases u <;> first | rfl | exact absurd rfl huv | exact absurd rfl hwv

/-- The substitution that maps both variables to `u` leaves a term without the other
variable as it is. -/
theorem ArityIntended.substTerm_bothTo (t : Term κ) (v u : Var) (huv : u ≠ v)
    (hv : v ∉ t.vars) : substTerm (ArityIntended.bothTo u) t = t := by
  cases t with
  | var w =>
    have hwv : w ≠ v := fun h => hv (h ▸ rfl)
    show Term.var u = Term.var w
    rw [ArityIntended.var_eq_other w v u huv hwv]
  | const c => rfl

/-- Not in the paper: the substitution that maps both variables to `u` changes only the
variable other than `u`, so it leaves an atom without this variable as it is.
Paper uses: none -/
theorem ArityIntended.substAtom_bothTo (γ : Atom ν κ) (v u : Var) (huv : u ≠ v)
    (hv : v ∉ γ.vars) : substAtom (ArityIntended.bothTo u) γ = γ := by
  have ht : ∀ t ∈ γ.terms, substTerm (ArityIntended.bothTo u) t = t :=
    fun t ht => ArityIntended.substTerm_bothTo t v u huv (fun h => hv ⟨t, ht, h⟩)
  cases γ with
  | eq s t =>
    show Atom.eq _ _ = _
    rw [ht s (List.mem_cons_self ..), ht t (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
  | ord o s t =>
    show Atom.ord o _ _ = _
    rw [ht s (List.mem_cons_self ..), ht t (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
  | rel R ts =>
    have ht' : ∀ t ∈ ts, substTerm (ArityIntended.bothTo u) t = t := ht
    show Atom.rel R (ts.map _) = _
    rw [List.map_congr_left ht', List.map_id']

/--
---
conclusion: Lax238815.ArityIntended.absent_variable
---
For a variable `v` that does not occur in `γ` and the other variable `u`, the paper applies
`(♥)` to `γ` and the substitution `ρ` that maps both variables to `u`.
Not in the paper: `ρ(γ) = γ`, so `(♥)` for `γ` and `ρ` says that `P_γ(x, y)` is equivalent to
`P_γ(u, u)`, whose truth does not depend on the element for `v`.
-/
theorem ArityIntended {ν κ B : Type} [Finite B] [Nonempty B] (O : Set OrdSym) (φ : Formula ν κ)
    (_hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ) :
    (Var.x ∉ γ.vars → ∀ b₁ b₁' b₂ : B,
      𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y) ↔
        𝔅.Sat (asg b₁' b₂) (fresh γ Term.x Term.y)) ∧
    (Var.y ∉ γ.vars → ∀ b₁ b₂ b₂' : B,
      𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y) ↔
        𝔅.Sat (asg b₁ b₂') (fresh γ Term.x Term.y)) := by
  -- paper: "If a variable does not occur in γ, then the truth of P_γ[b̄] does not depend on
  -- the corresponding element of b̄: apply (♥) to the substitution that maps both variables
  -- to the other one."
  -- `(♥)` for `γ` and the substitution `ρ` that maps both variables to `u`
  have h1 : ∀ (u : Var) (b₁ b₂ : B),
      (𝔅.Sat (asg b₁ b₂)
          (fresh (substAtom (Lax238815Proofs.ArityIntended.bothTo u) γ) Term.x Term.y) ↔
        𝔅.Sat (asg b₁ b₂) (fresh γ (Term.var u) (Term.var u))) :=
    fun u b₁ b₂ => Lax238815Proofs.ArityIntended.step2 O φ 𝔅 h𝔅 γ hγ u b₁ b₂
  -- not in the paper: `ρ(γ) = γ` when `u` is the other variable, since `ρ` changes only the
  -- variable that does not occur in `γ`
  have h2 : ∀ v u : Var, u ≠ v → v ∉ γ.vars →
      substAtom (Lax238815Proofs.ArityIntended.bothTo u) γ = γ :=
    fun v u huv hv => Lax238815Proofs.ArityIntended.substAtom_bothTo γ v u huv hv
  -- not in the paper: the statement names the two variables, first `x`, then `y`
  refine ⟨fun hx b₁ b₁' b₂ => ?_, fun hy b₁ b₂ b₂' => ?_⟩
  · -- the variable is `x`, the other one is `y`: `P_γ(x, y)` is equivalent to `P_γ(y, y)`
    have h3 := h1 Var.y b₁ b₂
    have h4 := h1 Var.y b₁' b₂
    rw [h2 Var.x Var.y (by decide) hx] at h3 h4
    -- not in the paper: the truth of `P_γ(y, y)` does not depend on the element for `x`
    have h5 : 𝔅.Sat (asg b₁ b₂) (fresh γ (Term.var Var.y) (Term.var Var.y)) ↔
        𝔅.Sat (asg b₁' b₂) (fresh γ (Term.var Var.y) (Term.var Var.y)) := Iff.rfl
    exact h3.trans (h5.trans h4.symm)
  · -- the variable is `y`, the other one is `x`: `P_γ(x, y)` is equivalent to `P_γ(x, x)`
    have h3 := h1 Var.x b₁ b₂
    have h4 := h1 Var.x b₁ b₂'
    rw [h2 Var.y Var.x (by decide) hy] at h3 h4
    -- not in the paper: the truth of `P_γ(x, x)` does not depend on the element for `y`
    have h5 : 𝔅.Sat (asg b₁ b₂) (fresh γ (Term.var Var.x) (Term.var Var.x)) ↔
        𝔅.Sat (asg b₁ b₂') (fresh γ (Term.var Var.x) (Term.var Var.x)) := Iff.rfl
    exact h3.trans (h5.trans h4.symm)

end Lax238815Proofs
