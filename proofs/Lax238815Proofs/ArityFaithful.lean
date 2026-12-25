import Lax238815.ArityFaithful
import Lax238815.ArityIntended
import Lax238815.Surrogates
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Back from the output of Step 2 to a model of the sentence

Step 2 of the reduction to Scott normal form is faithful. An ordered model `𝔅` of the output
is turned into a structure `𝔄` that reads every predicate of arity `0` or at least `3` off
the fresh predicates `P_γ`. By Claim A.1, `𝔄 ⊨ γ[b̄]` if and only if `𝔅 ⊨ P_γ[b̄]` for
`γ ∈ Γ⁺`, and an induction on subformulas gives `𝔄 ⊨ φ` from `𝔅 ⊨ ∀x∀y φ̂`. With the
intended interpretation of the fresh predicates for the other direction, the input has a
model on a domain if and only if the output has one.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ArityReduction Lax238815.FaithfulSteps Lax238815.EqualConstants
open Lax238815.ArityIntended Lax238815.ArityFaithful

variable {ν κ : Type}

/-- Paper: "By Claim A.1, 𝔄 ⊨ γ[b̄] if and only if 𝔅 ⊨ P_γ[b̄], for all γ ∈ Γ⁺ and
b̄ ∈ B²."
Paper uses: Lax238815.Surrogates.surrogates -/
theorem ArityFaithful.step1 {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ) (b₁ b₂ : B) :
    (back φ 𝔅).Sat (asg b₁ b₂) (.atom γ) ↔ 𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y) := by
  have hval : ∀ g : Var → B, (back φ 𝔅).val g = 𝔅.val g := by
    intro g
    funext t
    cases t <;> rfl
  have hγ' := hγ
  obtain ⟨γ₀, ⟨_, R, ts, rfl, hlen⟩, ρ, _, rfl⟩ := hγ'
  have hlen' : ((ts.map (substTerm ρ)).map ((back φ 𝔅).val (asg b₁ b₂))).length = 0 ∨
      3 ≤ ((ts.map (substTerm ρ)).map ((back φ 𝔅).val (asg b₁ b₂))).length := by
    rw [List.length_map, List.length_map]
    exact hlen
  show (if ((ts.map (substTerm ρ)).map ((back φ 𝔅).val (asg b₁ b₂))).length = 0 ∨
      3 ≤ ((ts.map (substTerm ρ)).map ((back φ 𝔅).val (asg b₁ b₂))).length then
      ∃ (w : List (Term κ)) (c₁ c₂ : B), Atom.rel R w ∈ GammaPlus φ ∧
        (ts.map (substTerm ρ)).map ((back φ 𝔅).val (asg b₁ b₂)) = tuple 𝔅 w c₁ c₂ ∧
          𝔅.Sat (asg c₁ c₂) (fresh (Atom.rel R w) Term.x Term.y)
      else 𝔅.rel (Sum.inl R) ((ts.map (substTerm ρ)).map ((back φ 𝔅).val (asg b₁ b₂)))) ↔ _
  rw [if_pos hlen', hval]
  constructor
  · rintro ⟨w, c₁, c₂, hw, heq, hsat⟩
    exact (Lax238815.Surrogates.surrogates O φ hφ 𝔅 h𝔅 R _ w hγ hw b₁ b₂ c₁ c₂ heq).mpr hsat
  · intro hsat
    exact ⟨_, b₁, b₂, hγ, rfl, hsat⟩

/--
---
conclusion: Lax238815.ArityFaithful.back_atom
assumptions:
  - Lax238815.Surrogates.surrogates
---
A tuple of `𝔄` in a predicate of arity `0` or at least `3` is some `w[b̄]` with
`P_{R(w)}[b̄]` true in `𝔅`; by Claim A.1 the truth of `P_{R(w)}[b̄]` depends only on the tuple.
-/
theorem ArityFaithful.back_atom {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ) (b₁ b₂ : B) :
    (back φ 𝔅).Sat (asg b₁ b₂) (.atom γ) ↔ 𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y) := by
  -- paper: "We turn 𝔅 into a structure 𝔄 by interpreting every predicate R of φ of arity 0
  -- or at least 3 as the set of all tuples w[b̄] with R(w) ∈ Γ⁺ and 𝔅 ⊨ P_{R(w)}[b̄]."
  -- (the structure `𝔄` is `back φ 𝔅`)
  -- paper: "By Claim A.1, 𝔄 ⊨ γ[b̄] if and only if 𝔅 ⊨ P_γ[b̄], for all γ ∈ Γ⁺ and
  -- b̄ ∈ B²."
  exact Lax238815Proofs.ArityFaithful.step1 O φ hφ 𝔅 h𝔅 γ hγ b₁ b₂

/-- Paper: "By induction on subformulæ, 𝔄 ⊨ φ follows from 𝔅 ⊨ ∀x∀y φ̂."
The claim proved by this induction, which the paper leaves unsaid: every formula `ψ` whose
atoms are atoms of `φ` (every subformula of `φ` is one) holds in `𝔄` under `g` if and only if
`ψ̂` holds in `𝔅` under `g`. Paper (proof of Corollary A.2): "Thus the induction on
subformulæ also goes through counting quantifiers."
The `Paper uses` entry is a reading: the first sentence cites nothing by number, and the case
of the atoms in `Γ` of its induction rests on the sentence before it in the paper (`back_atom`).
Paper uses: Lax238815.ArityFaithful.back_atom -/
theorem ArityFaithful.step2 {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (ψ : Formula ν κ) (hψ : ψ.atoms ⊆ φ.atoms) (g : Var → B) :
    (back φ 𝔅).Sat g ψ ↔ 𝔅.Sat g (hat ψ) := by
  have hval : ∀ g : Var → B, (back φ 𝔅).val g = 𝔅.val g := by
    intro g
    funext t
    cases t <;> rfl
  induction ψ generalizing g with
  | verum => exact Iff.rfl
  | atom a =>
    have ha : a ∈ φ.atoms := hψ (Set.mem_singleton a)
    cases a with
    | eq s t =>
      show (back φ 𝔅).val g s = (back φ 𝔅).val g t ↔ 𝔅.val g s = 𝔅.val g t
      rw [hval]
    | ord o s t =>
      show 𝔅.ord o ((back φ 𝔅).val g s) ((back φ 𝔅).val g t) ↔
        𝔅.ord o (𝔅.val g s) (𝔅.val g t)
      rw [hval]
    | rel R ts =>
      by_cases hlen : ts.length = 0 ∨ 3 ≤ ts.length
      · have hΓ : Atom.rel R ts ∈ GammaPlus φ := by
          refine ⟨Atom.rel R ts, ⟨ha, R, ts, rfl, hlen⟩, Term.var, fun v => Or.inl ⟨v, rfl⟩, ?_⟩
          have hid : ∀ t : Term κ, substTerm Term.var t = t := by
            intro t
            cases t <;> rfl
          show Atom.rel R ts = Atom.rel R (ts.map (substTerm Term.var))
          rw [List.map_congr_left (fun t _ => hid t), List.map_id']
        have h := Lax238815.ArityFaithful.back_atom O φ hφ 𝔅 h𝔅 (Atom.rel R ts) hΓ (g .x) (g .y)
        rw [FormulaFacts.asg_eta] at h
        show _ ↔ 𝔅.Sat g (if ts.length = 0 ∨ 3 ≤ ts.length then
          fresh (Atom.rel R ts) Term.x Term.y else Formula.rel (Sum.inl R) ts)
        rw [if_pos hlen]
        exact h
      · have hlen' : ¬ ((ts.map ((back φ 𝔅).val g)).length = 0 ∨
            3 ≤ (ts.map ((back φ 𝔅).val g)).length) := by
          rw [List.length_map]
          exact hlen
        show (if (ts.map ((back φ 𝔅).val g)).length = 0 ∨
            3 ≤ (ts.map ((back φ 𝔅).val g)).length then
            ∃ (w : List (Term κ)) (c₁ c₂ : B), Atom.rel R w ∈ GammaPlus φ ∧
              ts.map ((back φ 𝔅).val g) = tuple 𝔅 w c₁ c₂ ∧
                𝔅.Sat (asg c₁ c₂) (fresh (Atom.rel R w) Term.x Term.y)
            else 𝔅.rel (Sum.inl R) (ts.map ((back φ 𝔅).val g))) ↔
          𝔅.Sat g (if ts.length = 0 ∨ 3 ≤ ts.length then
            fresh (Atom.rel R ts) Term.x Term.y else Formula.rel (Sum.inl R) ts)
        rw [if_neg hlen', if_neg hlen, hval]
        exact Iff.rfl
  | neg ψ ih => exact not_congr (ih hψ g)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    exact and_congr (ih₁ (fun a ha => hψ (Or.inl ha)) g) (ih₂ (fun a ha => hψ (Or.inr ha)) g)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    exact or_congr (ih₁ (fun a ha => hψ (Or.inl ha)) g) (ih₂ (fun a ha => hψ (Or.inr ha)) g)
  | ex v ψ ih => exact exists_congr fun a => ih hψ (Function.update g v a)
  | all v ψ ih => exact forall_congr' fun a => ih hψ (Function.update g v a)
  | exGe n v ψ ih =>
    exact exists_congr fun s => and_congr Iff.rfl
      (forall₂_congr fun a _ => ih hψ (Function.update g v a))

/--
---
conclusion: Lax238815.ArityFaithful.back_model
assumptions:
  - Lax238815.ArityFaithful.back_atom
---
By induction, a subformula `ψ` of `φ` holds in `𝔄` under an assignment if and only if `ψ̂`
holds in `𝔅` under it; the atoms in `Γ` are the case of the fresh predicates. As `𝔅`
satisfies `∀x∀y φ̂`, the sentence `φ` holds in `𝔄`. The assumption `back_atom` is a reading:
the paper's sentence cites nothing by number, and the case of the atoms in `Γ` of its induction
rests on the sentence before it.
-/
theorem ArityFaithful.back_model {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅) :
    (back φ 𝔅).Models φ := by
  -- paper: "By induction on subformulæ, 𝔄 ⊨ φ follows from 𝔅 ⊨ ∀x∀y φ̂."
  -- the induction, at the subformula `φ` itself
  have h2 : ∀ g : Var → B, (back φ 𝔅).Sat g φ ↔ 𝔅.Sat g (hat φ) :=
    fun g => Lax238815Proofs.ArityFaithful.step2 O φ hφ 𝔅 h𝔅 φ (Set.Subset.refl _) g
  -- `𝔅 ⊨ ∀x∀y φ̂`: the formula `φ̂` holds in `𝔅` under every assignment
  have h3 : ∀ g : Var → B, 𝔅.Sat g (hat φ) := by
    intro g
    have h : 𝔅.Sat (Function.update (Function.update g .x (g .x)) .y (g .y)) (hat φ) :=
      h𝔅.hat g (g .x) (g .y)
    rw [Function.update_eq_self, Function.update_eq_self] at h
    exact h
  intro g
  exact (h2 g).mpr (h3 g)

/-- Paper: "Every ordered model of φ becomes one of the output once we interpret the
predicates P_γ as intended."
Paper uses: Lax238815.ArityIntended.intended_model -/
theorem ArityFaithful.step3 {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (𝔄 : Struct ν κ A)
    (hord : Ordered O 𝔄) (hmod : 𝔄.Models φ)
    (hdist : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d) :
    IsOutputModel O φ (intended 𝔄) := by
  exact Lax238815.ArityIntended.intended_model O φ hφ 𝔄 hord hmod hdist

/-- Paper: "By induction on subformulæ, 𝔄 ⊨ φ follows from 𝔅 ⊨ ∀x∀y φ̂."
Paper uses: Lax238815.ArityFaithful.back_model -/
theorem ArityFaithful.step4 {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅) :
    (back φ 𝔅).Models φ := by
  exact Lax238815.ArityFaithful.back_model O φ hφ 𝔅 h𝔅

/--
---
conclusion: Lax238815.ArityFaithful.arity_faithful
assumptions:
  - Lax238815.ArityIntended.intended_model
  - Lax238815.ArityFaithful.back_model
---
From a model of `φ` to one of the output: interpret the fresh predicates as intended. Back:
the structure `𝔄` built from a model `𝔅` of the output satisfies `φ`, and it has the
distinguished symbols of `𝔅`, so it is ordered. Not in the paper: `𝔄` also has the constants
of `𝔅`, so distinct constants of `φ` still denote distinct elements.
-/
theorem ArityFaithful (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) :
    FaithfulFrom 1 (fun A => DistinctModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔅 : Struct (ν ⊕ Atom ν κ) κ A, IsOutputModel O φ 𝔅) := by
  intro A _ hA
  -- paper (proof of Corollary A.2): "None of the three steps needs a second element in the
  -- domain, so one-element models require no separate treatment."
  -- not in the paper: a domain with at least one element is non-empty
  have hne : Nonempty A := (Nat.card_pos_iff.mp hA).1
  constructor
  · rintro ⟨𝔄, hord, hmod, hdist⟩
    -- paper: "Every ordered model of φ becomes one of the output once we interpret the
    -- predicates P_γ as intended."
    have h3 : IsOutputModel O φ (intended 𝔄) :=
      Lax238815Proofs.ArityFaithful.step3 O φ hφ 𝔄 hord hmod hdist
    exact ⟨(), intended 𝔄, h3⟩
  · -- paper: "Conversely, let 𝔅 be an ordered model of the output."
    rintro ⟨_, 𝔅, h𝔅⟩
    -- paper: "We turn 𝔅 into a structure 𝔄 by interpreting every predicate R of φ of arity
    -- 0 or at least 3 as the set of all tuples w[b̄] with R(w) ∈ Γ⁺ and 𝔅 ⊨ P_{R(w)}[b̄]."
    -- (the structure `𝔄` is `back φ 𝔅`)
    -- paper: "By induction on subformulæ, 𝔄 ⊨ φ follows from 𝔅 ⊨ ∀x∀y φ̂."
    have h4 : (back φ 𝔅).Models φ :=
      Lax238815Proofs.ArityFaithful.step4 O φ hφ 𝔅 h𝔅
    -- paper: "No step reinterprets a distinguished symbol, so all structures stay ordered."
    have h5 : Ordered O (back φ 𝔅) := h𝔅.ordered
    -- not in the paper: the constants of `𝔄` are those of `𝔅`, so distinct constants of `φ`
    -- still denote distinct elements
    have h6 : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts,
        (back φ 𝔅).const c = (back φ 𝔅).const d → c = d := h𝔅.distinct
    exact ⟨back φ 𝔅, h5, h4, h6⟩

end Lax238815Proofs
