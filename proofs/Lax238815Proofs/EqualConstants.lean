import Mathlib.Tactic
import Lax238815.EqualConstants
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Guessing which constants are equal

Step 1 of the reduction to Scott normal form is faithful, for one-element domains as well,
even if distinct constants of the output have to denote distinct elements. The paper's reason
is one clause: every structure matches exactly one guess.
The paper states this without proof.
The evident argument: a structure matches the guess that sends every constant of `φ` to a
constant of `φ` chosen for the element that it denotes, and any two maps that it matches have
the same classes, since `r c = r d` and `r' c = r' d` both say that `c` and `d` denote the same
element.

By the paper's clause, an ordered model of the input matches some guess, and it is a model of
the output of that run, in which every constant is replaced by the representative of its class,
and representatives of distinct classes denote distinct elements. The paper asserts the converse
without a reason. Not in the paper: a model of an output is read as a model of the input in
which every constant denotes the element of its representative.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FaithfulSteps Lax238815.EqualConstants

variable {ν κ : Type}

/-- The value of a term with every constant replaced by its image, in a structure `𝔅`, is the
value of the term in a structure `𝔄` in which `c` denotes what `r c` denotes in `𝔅`. -/
theorem EqualConstants.val_renTerm {A : Type} (𝔄 𝔅 : Struct ν κ A) (r : κ → κ) (g : Var → A)
    (t : Term κ) (h : ∀ c ∈ t.consts, 𝔅.const (r c) = 𝔄.const c) :
    𝔅.val g (renTerm r t) = 𝔄.val g t := by
  cases t with
  | var v => rfl
  | const c => exact h c (Set.mem_singleton c)

/-- The same for atoms, for structures with the same predicates and distinguished symbols. -/
theorem EqualConstants.holdsAtom_renAtom {A : Type} (𝔄 𝔅 : Struct ν κ A) (r : κ → κ)
    (hrel : 𝔅.rel = 𝔄.rel) (hord : 𝔅.ord = 𝔄.ord) (g : Var → A) (a : Atom ν κ)
    (h : ∀ c ∈ a.consts, 𝔅.const (r c) = 𝔄.const c) :
    𝔅.HoldsAtom g (renAtom r a) ↔ 𝔄.HoldsAtom g a := by
  have hval : ∀ t ∈ a.terms, 𝔅.val g (renTerm r t) = 𝔄.val g t := fun t ht =>
    EqualConstants.val_renTerm 𝔄 𝔅 r g t (fun c hc => h c ⟨t, ht, hc⟩)
  cases a with
  | eq s t =>
    show 𝔅.val g (renTerm r s) = 𝔅.val g (renTerm r t) ↔ 𝔄.val g s = 𝔄.val g t
    rw [hval s (by simp [Atom.terms]), hval t (by simp [Atom.terms])]
  | ord o s t =>
    show 𝔅.ord o (𝔅.val g (renTerm r s)) (𝔅.val g (renTerm r t)) ↔
      𝔄.ord o (𝔄.val g s) (𝔄.val g t)
    rw [hval s (by simp [Atom.terms]), hval t (by simp [Atom.terms]), hord]
  | rel P ts =>
    show 𝔅.rel P ((ts.map (renTerm r)).map (𝔅.val g)) ↔ 𝔄.rel P (ts.map (𝔄.val g))
    have hmap : (ts.map (renTerm r)).map (𝔅.val g) = ts.map (𝔄.val g) := by
      rw [List.map_map]
      exact List.map_congr_left (fun t ht => hval t ht)
    rw [hmap, hrel]

/-- The same for formulas: `ren r φ` holds in `𝔅` if and only if `φ` holds in `𝔄`. -/
theorem EqualConstants.sat_ren {A : Type} (𝔄 𝔅 : Struct ν κ A) (r : κ → κ)
    (hrel : 𝔅.rel = 𝔄.rel) (hord : 𝔅.ord = 𝔄.ord) (φ : Formula ν κ) :
    (∀ c ∈ φ.consts, 𝔅.const (r c) = 𝔄.const c) →
      ∀ g : Var → A, 𝔅.Sat g (ren r φ) ↔ 𝔄.Sat g φ := by
  induction φ with
  | verum => exact fun _ _ => Iff.rfl
  | atom a =>
    intro h g
    exact EqualConstants.holdsAtom_renAtom 𝔄 𝔅 r hrel hord g a (fun c hc => h c ⟨a, rfl, hc⟩)
  | neg φ ih =>
    intro h g
    exact not_congr (ih h g)
  | and φ ψ ih₁ ih₂ =>
    intro h g
    exact and_congr (ih₁ (fun c ⟨a, ha, hc⟩ => h c ⟨a, Or.inl ha, hc⟩) g)
      (ih₂ (fun c ⟨a, ha, hc⟩ => h c ⟨a, Or.inr ha, hc⟩) g)
  | or φ ψ ih₁ ih₂ =>
    intro h g
    exact or_congr (ih₁ (fun c ⟨a, ha, hc⟩ => h c ⟨a, Or.inl ha, hc⟩) g)
      (ih₂ (fun c ⟨a, ha, hc⟩ => h c ⟨a, Or.inr ha, hc⟩) g)
  | ex v φ ih =>
    intro h g
    exact exists_congr (fun a => ih h (Function.update g v a))
  | all v φ ih =>
    intro h g
    exact forall_congr' (fun a => ih h (Function.update g v a))
  | exGe n v φ ih =>
    intro h g
    exact exists_congr (fun s => and_congr Iff.rfl
      (forall₂_congr (fun a _ => ih h (Function.update g v a))))

/-- Every constant of `renAtom r a` is the image of a constant of `a`. -/
theorem EqualConstants.consts_renAtom (r : κ → κ) (a : Atom ν κ) (c : κ)
    (hc : c ∈ (renAtom r a).consts) : ∃ c' ∈ a.consts, r c' = c := by
  have hterms : (renAtom r a).terms = a.terms.map (renTerm r) := by
    cases a <;> rfl
  obtain ⟨t, ht, hct⟩ := hc
  rw [hterms, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  cases t' with
  | var v => exact absurd hct (Set.notMem_empty c)
  | const c' => exact ⟨c', ⟨_, ht', Set.mem_singleton c'⟩, (Set.mem_singleton_iff.mp hct).symm⟩

/-- Every constant of `ren r φ` is the image of a constant of `φ`. -/
theorem EqualConstants.consts_ren (r : κ → κ) (φ : Formula ν κ) (c : κ)
    (hc : c ∈ (ren r φ).consts) : ∃ c' ∈ φ.consts, r c' = c := by
  obtain ⟨a, ha, hca⟩ := hc
  obtain ⟨a', ha', rfl⟩ := (FormulaFacts.mem_atoms_ren r φ a).1 ha
  obtain ⟨c', hc', e⟩ := EqualConstants.consts_renAtom r a' c hca
  exact ⟨c', ⟨a', ha', hc'⟩, e⟩

/-- Paper: "every structure matches exactly one guess"
Paper uses: none -/
theorem EqualConstants.step1 {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A) :
    (∃ r : κ → κ, IsGuess φ r ∧ Matches φ 𝔄 r) ∧
      ∀ r r' : κ → κ, Matches φ 𝔄 r → Matches φ 𝔄 r' →
        ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, r c = r d ↔ r' c = r' d := by
  classical
  refine ⟨?_, ?_⟩
  · -- the representative of a class is a chosen constant of `φ` that denotes its element
    let rep : A → κ → κ := fun a c =>
      if h : ∃ d ∈ φ.consts, 𝔄.const d = a then Classical.choose h else c
    have hrep : ∀ a c, (∃ d ∈ φ.consts, 𝔄.const d = a) →
        rep a c ∈ φ.consts ∧ 𝔄.const (rep a c) = a := by
      intro a c h
      have hspec := Classical.choose_spec h
      simp only [rep, dif_pos h]
      exact hspec
    have hrep' : ∀ a c c', (∃ d ∈ φ.consts, 𝔄.const d = a) → rep a c = rep a c' := by
      intro a c c' h
      simp only [rep, dif_pos h]
    have hden : ∀ c ∈ φ.consts, 𝔄.const (rep (𝔄.const c) c) = 𝔄.const c := fun c hc =>
      (hrep (𝔄.const c) c ⟨c, hc, rfl⟩).2
    refine ⟨fun c => rep (𝔄.const c) c, ?_, ?_⟩
    · intro c hc
      refine ⟨(hrep (𝔄.const c) c ⟨c, hc, rfl⟩).1, ?_⟩
      show rep (𝔄.const (rep (𝔄.const c) c)) (rep (𝔄.const c) c) = rep (𝔄.const c) c
      rw [hden c hc]
      exact hrep' _ _ _ ⟨c, hc, rfl⟩
    · intro c hc d hd
      constructor
      · intro h
        have h' : 𝔄.const (rep (𝔄.const c) c) = 𝔄.const (rep (𝔄.const d) d) :=
          congrArg 𝔄.const h
        rw [hden c hc, hden d hd] at h'
        exact h'
      · intro h
        show rep (𝔄.const c) c = rep (𝔄.const d) d
        rw [h]
        exact hrep' _ _ _ ⟨d, hd, rfl⟩
  · intro r r' h h' c hc d hd
    exact (h c hc d hd).trans (h' c hc d hd).symm

/-- Paper: "As every structure matches exactly one guess,"
Paper uses: Lax238815.EqualConstants.exactly_one_guess -/
theorem EqualConstants.step2 {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A) :
    (∃ r : κ → κ, IsGuess φ r ∧ Matches φ 𝔄 r) ∧
      ∀ r r' : κ → κ, Matches φ 𝔄 r → Matches φ 𝔄 r' →
        ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, r c = r d ↔ r' c = r' d := by
  exact Lax238815.EqualConstants.exactly_one_guess φ 𝔄

/-- Paper: "this is faithful even if we require that distinct constants of the output denote
distinct elements." (the direction from a model of the input to a model of an output)
Paper uses: none -/
theorem EqualConstants.step3 {A : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (𝔄 : Struct ν κ A) (r : κ → κ) (hr : IsGuess φ r) (hmatch : Matches φ 𝔄 r)
    (hord : Ordered O 𝔄) (hmod : 𝔄.Models φ) :
    DistinctModelOn O A (ren r φ) := by
  -- a constant and its representative denote the same element
  have hagree : ∀ c ∈ φ.consts, 𝔄.const (r c) = 𝔄.const c := fun c hc =>
    ((hmatch c hc (r c) (hr c hc).1).1 (hr c hc).2.symm).symm
  refine ⟨𝔄, hord, fun g => (EqualConstants.sat_ren 𝔄 𝔄 r rfl rfl φ hagree g).2 (hmod g), ?_⟩
  intro c hc d hd hcd
  obtain ⟨c', hc', rfl⟩ := EqualConstants.consts_ren r φ c hc
  obtain ⟨d', hd', rfl⟩ := EqualConstants.consts_ren r φ d hd
  exact (hmatch c' hc' d' hd').2
    ((hagree c' hc').symm.trans (hcd.trans (hagree d' hd')))

/-- Not in the paper: an argument for the converse direction of faithfulness, which the paper
asserts but which its reason (every structure matches a guess) does not cover. A model of the
output of the run with the map `r`, with every constant `c` reinterpreted as the element that
`r c` denotes, is a model of the input; its distinguished symbols are not reinterpreted.
Paper uses: none -/
theorem EqualConstants.model_of_output {A : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (r : κ → κ) (hout : DistinctModelOn O A (ren r φ)) :
    ModelOn O A φ := by
  obtain ⟨𝔅, hord, hmod, _⟩ := hout
  refine ⟨⟨𝔅.rel, fun c => 𝔅.const (r c), 𝔅.ord⟩, hord, fun g => ?_⟩
  exact (EqualConstants.sat_ren ⟨𝔅.rel, fun c => 𝔅.const (r c), 𝔅.ord⟩ 𝔅 r rfl rfl φ
    (fun _ _ => rfl) g).1 (hmod g)

/--
---
conclusion: Lax238815.EqualConstants.exactly_one_guess
---
The paper states this without proof.
The evident argument: a structure matches the guess that sends every constant of `φ` to a
constant of `φ` chosen for the element that it denotes, and any two maps that it matches have
the same classes, since `r c = r d` and `r' c = r' d` both say that `c` and `d` denote the same
element.
-/
theorem EqualConstants.exactly_one_guess {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A) :
    (∃ r : κ → κ, IsGuess φ r ∧ Matches φ 𝔄 r) ∧
      ∀ r r' : κ → κ, Matches φ 𝔄 r → Matches φ 𝔄 r' →
        ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, r c = r d ↔ r' c = r' d := by
  -- paper: "every structure matches exactly one guess"
  have h := EqualConstants.step1 φ 𝔄
  exact h

/--
---
conclusion: Lax238815.EqualConstants.equal_constants
assumptions:
  - Lax238815.EqualConstants.exactly_one_guess
---
An ordered model of the input matches a guess, and it is a model of the output of that run
in which distinct constants denote distinct elements. The paper asserts the converse without
a reason. Not in the paper: a model of an output is read as a model of the input in which
every constant denotes the element of its representative.
-/
theorem EqualConstants (O : Set OrdSym) (φ : Formula ν κ)
    (_hφ : φ ∈ (C2 O : Set (Formula ν κ))) :
    FaithfulFrom 1 (fun A => ModelOn O A φ)
      (fun (r : {r : κ → κ // IsGuess φ r}) A => DistinctModelOn O A (ren r.1 φ)) := by
  -- a finite set `A` with at least one element
  intro A _ _hA
  constructor
  · -- an ordered model `𝔄` of the input with domain `A`
    rintro ⟨𝔄, hord, hmod⟩
    -- paper: "As every structure matches exactly one guess,"
    have hone := Lax238815Proofs.EqualConstants.step2 φ 𝔄
    obtain ⟨⟨r, hr, hmatch⟩, _hunique⟩ := hone
    -- paper: "this is faithful even if we require that distinct constants of the output
    -- denote distinct elements."
    have hout : DistinctModelOn O A (ren r φ) :=
      Lax238815Proofs.EqualConstants.step3 O φ 𝔄 r hr hmatch hord hmod
    exact ⟨⟨r, hr⟩, hout⟩
  · -- not in the paper: the converse, asserted without a reason: a model of the output of
    -- some run yields a model of the input
    rintro ⟨r, hout⟩
    exact Lax238815Proofs.EqualConstants.model_of_output O φ r.1 hout

end Lax238815Proofs
