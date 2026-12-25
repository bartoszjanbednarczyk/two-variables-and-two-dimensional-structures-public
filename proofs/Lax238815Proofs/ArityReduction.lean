import Lax238815.ArityReduction
import Mathlib.Data.Set.Finite.Lattice

set_option linter.unusedVariables.analyzeTactics true

/-!
# The set `Γ⁺` of Step 2: closure under substitutions and its size

Step 2 of the reduction to Scott normal form takes the set `Γ` of the atoms of `φ` whose
predicate has arity `0` or at least `3`, and the set `Γ⁺` of the atoms `ρ(γ)` for `γ ∈ Γ`
and substitutions `ρ`. The paper states in one sentence, without a proof, that `Γ⁺` is
closed under substitutions and that `|Γ⁺| ≤ |φ| · (|C| + 2)²`. Not in the paper: the first
clause holds because two substitutions compose to a substitution; the second because `φ` has
at most `|φ|` atoms and a substitution is given by its two values among the `|C| + 2` letters.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.ArityReduction

variable {ν κ : Type}

/-- Applying `σ` and then `ρ` to a term is applying their composition `v ↦ ρ(σ(v))`. -/
theorem ArityReduction.substTerm_comp (ρ σ : Var → Term κ) (t : Term κ) :
    substTerm ρ (substTerm σ t) = substTerm (fun v => substTerm ρ (σ v)) t := by
  cases t <;> rfl

/-- Applying `σ` and then `ρ` to an atom is applying their composition `v ↦ ρ(σ(v))`. -/
theorem ArityReduction.substAtom_comp (ρ σ : Var → Term κ) (γ : Atom ν κ) :
    substAtom ρ (substAtom σ γ) = substAtom (fun v => substTerm ρ (σ v)) γ := by
  cases γ with
  | eq s t => simp only [substAtom, ArityReduction.substTerm_comp]
  | ord o s t => simp only [substAtom, ArityReduction.substTerm_comp]
  | rel R ts =>
    simp only [substAtom, List.map_map, Atom.rel.injEq, true_and]
    exact List.map_congr_left fun t _ => ArityReduction.substTerm_comp ρ σ t

/-- The composition `v ↦ ρ(σ(v))` of two substitutions is a substitution. -/
theorem ArityReduction.isSubst_comp (φ : Formula ν κ) (ρ σ : Var → Term κ)
    (hρ : IsSubst φ ρ) (hσ : IsSubst φ σ) : IsSubst φ (fun v => substTerm ρ (σ v)) := by
  intro v
  rcases hσ v with ⟨v', hv'⟩ | ⟨c, hc, hv⟩
  · simp only [hv', substTerm]
    exact hρ v'
  · exact Or.inr ⟨c, hc, by simp only [hv, substTerm]⟩

/-- Paper: "This set is closed under substitutions, …"
Paper uses: none -/
theorem ArityReduction.step1 (φ : Formula ν κ) (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ)
    (ρ : Var → Term κ) (hρ : IsSubst φ ρ) : substAtom ρ γ ∈ GammaPlus φ := by
  obtain ⟨γ₀, hγ₀, σ, hσ, rfl⟩ := hγ
  exact ⟨γ₀, hγ₀, fun v => substTerm ρ (σ v),
    ArityReduction.isSubst_comp φ ρ σ hρ hσ, ArityReduction.substAtom_comp ρ σ γ₀⟩

/--
---
conclusion: Lax238815.ArityReduction.gammaPlus_closed
---
The paper states the closure without a proof: it is the first clause of one sentence of
Step 2.
-/
theorem ArityReduction.gammaPlus_closed (φ : Formula ν κ) (γ : Atom ν κ)
    (hγ : γ ∈ GammaPlus φ) (ρ : Var → Term κ) (hρ : IsSubst φ ρ) :
    substAtom ρ γ ∈ GammaPlus φ := by
  -- paper: "This set is closed under substitutions, …"
  exact Lax238815Proofs.ArityReduction.step1 φ γ hγ ρ hρ

/-- A formula has finitely many atoms. -/
theorem ArityReduction.atoms_finite (φ : Formula ν κ) : φ.atoms.Finite := by
  induction φ with
  | verum => exact Set.finite_empty
  | atom a => exact Set.finite_singleton a
  | neg _ ih => exact ih
  | and _ _ ihφ ihψ => exact ihφ.union ihψ
  | or _ _ ihφ ihψ => exact ihφ.union ihψ
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih
  | exGe _ _ _ ih => exact ih

/-- A formula has at most as many atoms as its size. -/
theorem ArityReduction.atoms_ncard_le (φ : Formula ν κ) : φ.atoms.ncard ≤ φ.size := by
  induction φ with
  | verum => simp only [Formula.atoms, Set.ncard_empty, Nat.zero_le]
  | atom a =>
    simp only [Formula.atoms, Set.ncard_singleton, Formula.size]
    cases a <;> simp only [Atom.size] <;> omega
  | neg φ ih =>
    simp only [Formula.atoms, Formula.size]
    omega
  | and φ ψ ihφ ihψ =>
    have h := Set.ncard_union_le φ.atoms ψ.atoms
    simp only [Formula.atoms, Formula.size]
    omega
  | or φ ψ ihφ ihψ =>
    have h := Set.ncard_union_le φ.atoms ψ.atoms
    simp only [Formula.atoms, Formula.size]
    omega
  | ex v φ ih =>
    simp only [Formula.atoms, Formula.size]
    omega
  | all v φ ih =>
    simp only [Formula.atoms, Formula.size]
    omega
  | exGe n v φ ih =>
    simp only [Formula.atoms, Formula.size]
    omega

/-- A term has finitely many constants. -/
theorem ArityReduction.term_consts_finite (t : Term κ) : t.consts.Finite := by
  cases t with
  | var v => exact Set.finite_empty
  | const c => exact Set.finite_singleton c

/-- An atom has finitely many constants. -/
theorem ArityReduction.atom_consts_finite (a : Atom ν κ) : a.consts.Finite := by
  have h : a.consts = ⋃ t ∈ {t | t ∈ a.terms}, t.consts := by
    ext c
    simp only [Atom.consts, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  exact Set.Finite.biUnion (List.finite_toSet a.terms) fun t _ =>
    ArityReduction.term_consts_finite t

/-- A formula has finitely many constants. -/
theorem ArityReduction.consts_finite (φ : Formula ν κ) : φ.consts.Finite := by
  have h : φ.consts = ⋃ a ∈ φ.atoms, a.consts := by
    ext c
    simp only [Formula.consts, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  exact Set.Finite.biUnion (ArityReduction.atoms_finite φ) fun a _ =>
    ArityReduction.atom_consts_finite a

/-- The letters that a substitution may take as values: `x`, `y` and the constants of `φ`. -/
def ArityReduction.letters (φ : Formula ν κ) : Set (Term κ) :=
  insert Term.x (insert Term.y (Term.const '' φ.consts))

/-- There are finitely many letters. -/
theorem ArityReduction.letters_finite (φ : Formula ν κ) :
    (ArityReduction.letters φ).Finite :=
  (((ArityReduction.consts_finite φ).image Term.const).insert Term.y).insert Term.x

/-- There are at most `|C| + 2` letters. -/
theorem ArityReduction.letters_ncard_le (φ : Formula ν κ) :
    (ArityReduction.letters φ).ncard ≤ φ.consts.ncard + 2 := by
  have h1 := Set.ncard_insert_le (Term.x : Term κ) (insert Term.y (Term.const '' φ.consts))
  have h2 := Set.ncard_insert_le (Term.y : Term κ) (Term.const '' φ.consts)
  have h3 := Set.ncard_image_le (f := (Term.const : κ → Term κ))
    (ArityReduction.consts_finite φ)
  unfold ArityReduction.letters
  omega

/-- A value of a substitution is a letter. -/
theorem ArityReduction.isSubst_mem_letters (φ : Formula ν κ) (ρ : Var → Term κ)
    (hρ : IsSubst φ ρ) (v : Var) : ρ v ∈ ArityReduction.letters φ := by
  rcases hρ v with ⟨v', hv'⟩ | ⟨c, hc, hv⟩
  · rw [hv']
    cases v'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [hv]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩)

/-- The map with the values `s` at `x` and `t` at `y`. -/
def ArityReduction.pair (s t : Term κ) : Var → Term κ
  | .x => s
  | .y => t

/-- `Γ⁺` is contained in the image of the triples of an atom of `φ` and two letters, under
the map that applies to the atom the substitution with these two values. -/
theorem ArityReduction.gammaPlus_subset_image (φ : Formula ν κ) :
    GammaPlus φ ⊆ (fun p : Atom ν κ × Term κ × Term κ =>
      substAtom (ArityReduction.pair p.2.1 p.2.2) p.1) ''
        (φ.atoms ×ˢ ArityReduction.letters φ ×ˢ ArityReduction.letters φ) := by
  rintro γ' ⟨γ, hγ, ρ, hρ, rfl⟩
  refine ⟨(γ, ρ .x, ρ .y), ⟨hγ.1, ArityReduction.isSubst_mem_letters φ ρ hρ .x,
    ArityReduction.isSubst_mem_letters φ ρ hρ .y⟩, ?_⟩
  have h : ArityReduction.pair (ρ .x) (ρ .y) = ρ := by
    funext v
    cases v <;> rfl
  simp only [h]

/-- Paper: "…, and |Γ⁺| ≤ |φ| · (|C| + 2)²."
Paper uses: none -/
theorem ArityReduction.step2 (φ : Formula ν κ) :
    (GammaPlus φ).Finite ∧ (GammaPlus φ).ncard ≤ φ.size * (φ.consts.ncard + 2) ^ 2 := by
  have hfin : (φ.atoms ×ˢ ArityReduction.letters φ ×ˢ ArityReduction.letters φ).Finite :=
    (ArityReduction.atoms_finite φ).prod
      ((ArityReduction.letters_finite φ).prod (ArityReduction.letters_finite φ))
  have hsub := ArityReduction.gammaPlus_subset_image φ
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  calc (GammaPlus φ).ncard
      ≤ ((fun p : Atom ν κ × Term κ × Term κ =>
          substAtom (ArityReduction.pair p.2.1 p.2.2) p.1) ''
            (φ.atoms ×ˢ ArityReduction.letters φ ×ˢ ArityReduction.letters φ)).ncard :=
        Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ (φ.atoms ×ˢ ArityReduction.letters φ ×ˢ ArityReduction.letters φ).ncard :=
        Set.ncard_image_le hfin
    _ = φ.atoms.ncard *
          ((ArityReduction.letters φ).ncard * (ArityReduction.letters φ).ncard) := by
        rw [Set.ncard_prod, Set.ncard_prod]
    _ ≤ φ.size * ((φ.consts.ncard + 2) * (φ.consts.ncard + 2)) :=
        Nat.mul_le_mul (ArityReduction.atoms_ncard_le φ)
          (Nat.mul_le_mul (ArityReduction.letters_ncard_le φ)
            (ArityReduction.letters_ncard_le φ))
    _ = φ.size * (φ.consts.ncard + 2) ^ 2 := by
        rw [Nat.pow_two]

/--
---
conclusion: Lax238815.ArityReduction.gammaPlus_card
---
The paper states the bound without a proof: it is the second clause of one sentence of
Step 2.
-/
theorem ArityReduction (φ : Formula ν κ) :
    (GammaPlus φ).Finite ∧ (GammaPlus φ).ncard ≤ φ.size * (φ.consts.ncard + 2) ^ 2 := by
  -- paper: "…, and |Γ⁺| ≤ |φ| · (|C| + 2)²."
  exact Lax238815Proofs.ArityReduction.step2 φ

end Lax238815Proofs
