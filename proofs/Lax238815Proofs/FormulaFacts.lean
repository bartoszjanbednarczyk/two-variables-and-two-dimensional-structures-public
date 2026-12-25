import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Lax238815.Syntax
import Lax238815.Semantics
import Lax238815.OrderedStructures
import Lax238815.ScottNormalForm
import Lax238815.Types
import Lax238815.TreeFormula
import Lax238815.SentenceCodes
import Lax238815.EqualConstants
import Lax238815.ArityReduction
import Lax238815.ConstantElimination
import Lax238815.QuantifierElimination
import Lax238815.ThreeConditions

/-!
# Facts about formulas, linear orders and lists

Elementary facts about the formulas of `Lax238815.Syntax` and their truth in structures, used
by many proofs, with two small sections on linear orders and on lists. The facts on unary
atoms (`sat_unary`, `size_unary`) concern the signature of the configuration tree
(`Lax238815.TreeFormula`), and `atom_in_sig` concerns the atoms over a signature
(`Lax238815.Types`). Three sections concern the transformations of formulas defined in
`Lax238815.EqualConstants`, `Lax238815.SentenceCodes`, `Lax238815.ArityReduction` and
`Lax238815.ConstantElimination`. Two lemmas use notions of two further concept modules:
the exchange `other` of the variables from `Lax238815.QuantifierElimination`
(`asg_comp_other`), and the conditions `TypesEntail` and `Witnesses` from
`Lax238815.ThreeConditions` (`sat_scott_iff`).

The sections, in order:

* the truth of conjunctions and disjunctions of lists, of implications, of equivalences and of
  unary atoms (`sat_bigAnd`, `sat_bigOr`, `sat_imp`, `sat_iff`, `sat_unary`), and of
  conjunctions in a structure (`models_and`, `models_bigAnd`);
* the assignments of the two variables: the assignment `x ↦ a`, `y ↦ b` is obtained by two
  updates (`update_update`); every assignment has this form (`asg_eta`), and so has one such
  assignment after one update (`update_asg_x`, `update_asg_y`) or after exchanging the
  variables (`asg_comp_other`);
* the truth of the sentence in Scott normal form, read off its shape (`sat_universal`,
  `sat_existential`, `sat_scott`), and as conditions (ii) and (iii) of the three conditions
  (`sat_scott_iff`);
* the atoms, the free variables, the counting quantifiers and the quantifiers of conjunctions
  of lists, the atoms of the conjuncts of the sentence in Scott normal form, and conjunctions
  of sentences of `C²[O]` and of `FO²[O]` (`atoms_bigAnd`, `mem_atoms_bigAnd`, `atoms_chi`,
  `atoms_chis`, `freeVars_bigAnd`, `countingFree_bigAnd`, `quantifierFree_bigAnd`,
  `quantifierFree_bigOr`, `bigAnd_mem_C2`, `bigAnd_mem_FO2`);
* congruence of truth: a formula has the same truth value in two structures on one domain
  whenever each of its atoms has under every assignment, a term has the same value and a
  formula the same truth value under two assignments that agree on its (free) variables, and
  a quantifier-free formula has the same truth value in two structures, under two
  assignments, whenever each of its atoms has (`sat_congr_atoms`, `term_val_congr`,
  `sat_congr_asg`, `qf_sat_congr`);
* the atoms of a formula: as a list, and as atoms over the signature of the formula when its
  distinguished symbols lie in `O` (`atomList`, `mem_atomList`, `atom_in_sig`);
* replacing constants by constants (`Lax238815.EqualConstants.ren`) and numbering the names
  (`Lax238815.SentenceCodes.number`) keep the variables, the free variables, the absence of
  counting quantifiers and the size, and send the atoms to their images (`vars_renAtom`,
  `freeVars_ren`, `mem_atoms_ren`, `countingFree_ren`, `size_ren`, `vars_numberAtom`,
  `freeVars_number`, `mem_atoms_number`, `countingFree_number`, `size_number`); numbering
  keeps the absence of quantifiers (`quantifierFree_number`), and a numbered formula holds in
  a structure over the numbers exactly when the formula holds in the matching structure over
  the names (`val_numberTerm`, `sat_number`);
* the atoms of `φ̂` (`Lax238815.ArityReduction.hat`) and of the images of atoms in it
  (`mem_atoms_hat`, `atoms_hatAtom`), the identity substitution `substAtom Term.var`
  (`substAtom_var`), and the terms of an atom with a constant replaced by a variable,
  `replAtom` (`terms_replAtom`);
* bounds on the sizes of conjunctions and disjunctions of lists, the sizes of equivalences
  and of unary atoms, lower bounds on the sizes of atoms and formulas, and a bound on the
  number of atoms of a formula (`size_bigAnd_le`, `size_bigOr_le`, `size_iff`, `size_unary`,
  `one_le_atom_size`, `one_le_size`, `length_atomList`);
* linear orders: the strict part is transitive, and successors and predecessors are unique
  (`strict_trans`, `succ_unique`, `pred_unique`);
* the length of a flattened list (`length_flatMap_le`).
-/

namespace Lax238815Proofs.FormulaFacts

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.ConfigurationTree Lax238815.TreeFormula
open Lax238815.Types Lax238815.ThreeConditions

variable {ν κ A : Type}

/-! ### Truth -/

/-- A conjunction of a list of formulas holds if and only if every formula of the list
holds. -/
theorem sat_bigAnd (𝔄 : Struct ν κ A) (g : Var → A) (l : List (Formula ν κ)) :
    𝔄.Sat g (Formula.bigAnd l) ↔ ∀ φ ∈ l, 𝔄.Sat g φ := by
  induction l with
  | nil => simp [Formula.bigAnd, Struct.Sat]
  | cons φ l ih => simp [Formula.bigAnd, Struct.Sat, ih]

/-- A disjunction of a list holds if and only if one of its members holds. -/
theorem sat_bigOr (𝔄 : Struct ν κ A) (g : Var → A) (l : List (Formula ν κ)) :
    𝔄.Sat g (Formula.bigOr l) ↔ ∃ φ ∈ l, 𝔄.Sat g φ := by
  induction l with
  | nil => simp [Formula.bigOr, Struct.Sat]
  | cons φ l ih => simp [Formula.bigOr, Struct.Sat, ih]

/-- An implication holds if and only if its premise implies its conclusion. -/
theorem sat_imp (𝔄 : Struct ν κ A) (g : Var → A) (φ ψ : Formula ν κ) :
    𝔄.Sat g (Formula.imp φ ψ) ↔ (𝔄.Sat g φ → 𝔄.Sat g ψ) := by
  simp only [Formula.imp, Struct.Sat]
  tauto

/-- An equivalence holds if and only if its two sides have the same truth value. -/
theorem sat_iff (𝔄 : Struct ν κ A) (g : Var → A) (φ ψ : Formula ν κ) :
    𝔄.Sat g (Formula.iff φ ψ) ↔ (𝔄.Sat g φ ↔ 𝔄.Sat g ψ) := by
  simp only [Formula.iff, Struct.Sat, sat_imp]
  tauto

/-- The truth of the atom `P(t)`. -/
theorem sat_unary {α : Type} (𝔅 : Struct (Name α) Empty A) (g : Var → A) (P : Name α)
    (t : Term Empty) : 𝔅.Sat g (unary P t) ↔ 𝔅.rel P [𝔅.val g t] :=
  Iff.rfl

/-- A conjunction holds in a structure if and only if both conjuncts do. -/
theorem models_and (𝔄 : Struct ν κ A) (φ ψ : Formula ν κ) :
    𝔄.Models (.and φ ψ) ↔ 𝔄.Models φ ∧ 𝔄.Models ψ :=
  ⟨fun h => ⟨fun g => (h g).1, fun g => (h g).2⟩, fun h g => ⟨h.1 g, h.2 g⟩⟩

/-- A structure is a model of a conjunction of a list exactly when it is a model of all its
members. -/
theorem models_bigAnd (𝔄 : Struct ν κ A) (l : List (Formula ν κ)) :
    𝔄.Models (Formula.bigAnd l) ↔ ∀ σ ∈ l, 𝔄.Models σ := by
  unfold Struct.Models
  simp only [sat_bigAnd]
  exact ⟨fun h σ hσ g => h g σ hσ, fun h g σ hσ => h σ hσ g⟩

/-! ### Assignments of the two variables -/

/-- Assigning `a` to `x` and then `b` to `y` gives the assignment `x ↦ a`, `y ↦ b`. -/
theorem update_update (g : Var → A) (a b : A) :
    Function.update (Function.update g Var.x a) Var.y b = asg a b := by
  funext v
  cases v <;> simp [asg, Function.update]

/-- An assignment is `x ↦ g(x)`, `y ↦ g(y)`. -/
theorem asg_eta (g : Var → A) : asg (g Var.x) (g Var.y) = g := by
  funext v
  cases v <;> rfl

/-- Assigning `c` to `x` in the assignment `x ↦ a`, `y ↦ b` gives `x ↦ c`, `y ↦ b`. -/
theorem update_asg_x (a b c : A) : Function.update (asg a b) Var.x c = asg c b := by
  funext u
  cases u <;> rfl

/-- Assigning `c` to `y` in the assignment `x ↦ a`, `y ↦ b` gives `x ↦ a`, `y ↦ c`. -/
theorem update_asg_y (a b c : A) : Function.update (asg a b) Var.y c = asg a c := by
  funext u
  cases u <;> rfl

/-- The assignment `x ↦ a`, `y ↦ b` composed with the exchange `other` of the variables is
`x ↦ b`, `y ↦ a`. -/
theorem asg_comp_other (a b : A) :
    asg a b ∘ Lax238815.QuantifierElimination.other = asg b a := by
  funext v
  cases v <;> rfl

/-! ### The sentence in Scott normal form -/

/-- The formula `∀x∀y χ` holds under an assignment if and only if `χ` holds at every pair of
elements. -/
theorem sat_universal (𝔄 : Struct ν κ A) (g : Var → A) (χ : Formula ν κ) :
    𝔄.Sat g (.all .x (.all .y χ)) ↔ ∀ a b, 𝔄.Sat (asg a b) χ := by
  simp only [Struct.Sat, update_update]

/-- The formula `∀x∃y (x ≠ y ∧ ψ)` holds under an assignment if and only if every element `a`
has an element `b ≠ a` with `ψ[a, b]`. -/
theorem sat_existential (𝔄 : Struct ν κ A) (g : Var → A) (ψ : Formula ν κ) :
    𝔄.Sat g (.all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) ψ))) ↔
      ∀ a, ∃ b, b ≠ a ∧ 𝔄.Sat (asg a b) ψ := by
  simp only [Struct.Sat, update_update, Formula.eq, Struct.HoldsAtom,
    Term.x, Term.y, Struct.val, asg]
  exact forall_congr' fun a => exists_congr fun b => and_congr_left' ne_comm

/-- The sentence holds under an assignment if and only if `χ` holds at every pair of
elements and every element has, for every `i`, an element other than itself with `χᵢ`. -/
theorem sat_scott {m : ℕ} (𝔄 : Struct ν κ A) (g : Var → A)
    (χ : Formula ν κ) (χs : Fin m → Formula ν κ) :
    𝔄.Sat g (scott χ χs) ↔
      (∀ a b, 𝔄.Sat (asg a b) χ) ∧ ∀ i a, ∃ b, b ≠ a ∧ 𝔄.Sat (asg a b) (χs i) := by
  unfold scott
  rw [Struct.Sat, sat_universal, sat_bigAnd]
  refine and_congr_right fun _ => ?_
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    sat_existential]

/-- The sentence in Scott normal form with conjuncts `χ` and `χs` holds in `𝔄`, under an
assignment `g`, exactly if every realised type entails `χ` (condition (ii)) and every element has
witnesses for the `χs` (condition (iii)). -/
theorem sat_scott_iff (𝔄 : Struct ν κ A) {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (g : Var → A) :
    𝔄.Sat g (scott χ χs) ↔ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w := by
  rw [sat_scott]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨fun a => h₁ a a, fun a b _ => h₁ a b⟩, fun a => ?_⟩
    choose w hw using fun i => h₂ i a
    exact ⟨w, hw⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨fun a b => ?_, fun i a => ?_⟩
    · by_cases h : a = b
      · subst h
        exact h₁ a
      · exact h₂ a b h
    · obtain ⟨w, hw⟩ := h₃ a
      exact ⟨w i, hw i⟩

/-! ### Syntax of conjunctions of lists -/

/-- The atoms of a member of a list are among the atoms of the conjunction of the list. -/
theorem atoms_bigAnd (l : List (Formula ν κ)) (φ : Formula ν κ)
    (hφ : φ ∈ l) : φ.atoms ⊆ (Formula.bigAnd l).atoms := by
  induction l with
  | nil => cases hφ
  | cons ψ l ih =>
    rcases List.mem_cons.1 hφ with rfl | h
    · exact fun α hα => Or.inl hα
    · exact fun α hα => Or.inr (ih h hα)

/-- The atoms of a conjunction of a list are the atoms of its members. -/
theorem mem_atoms_bigAnd (l : List (Formula ν κ)) (a : Atom ν κ) :
    a ∈ (Formula.bigAnd l).atoms ↔ ∃ σ ∈ l, a ∈ σ.atoms := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.atoms]
  | cons σ l ih => simp [Formula.bigAnd, Formula.atoms, ih]

/-- The atoms of the universal conjunct are atoms of the sentence. -/
theorem atoms_chi {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) :
    χ.atoms ⊆ (scott χ χs).atoms := fun _ hα => Or.inl hα

/-- The atoms of an existential conjunct are atoms of the sentence. -/
theorem atoms_chis {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (i : Fin m) :
    (χs i).atoms ⊆ (scott χ χs).atoms := fun _ hα =>
  Or.inr (atoms_bigAnd _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩) (Or.inr hα))

/-- The free variables of a conjunction of a list are the free variables of its members. -/
theorem freeVars_bigAnd (l : List (Formula ν κ)) (v : Var) :
    v ∈ (Formula.bigAnd l).freeVars ↔ ∃ σ ∈ l, v ∈ σ.freeVars := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.freeVars]
  | cons σ l ih => simp [Formula.bigAnd, Formula.freeVars, ih]

/-- A conjunction of a list has no counting quantifiers exactly when its members have
none. -/
theorem countingFree_bigAnd (l : List (Formula ν κ)) :
    (Formula.bigAnd l).CountingFree ↔ ∀ σ ∈ l, σ.CountingFree := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.CountingFree]
  | cons σ l ih => simp [Formula.bigAnd, Formula.CountingFree, ih]

/-- A conjunction of quantifier-free formulas is quantifier-free. -/
theorem quantifierFree_bigAnd {l : List (Formula ν κ)}
    (h : ∀ φ ∈ l, φ.QuantifierFree) : (Formula.bigAnd l).QuantifierFree := by
  induction l with
  | nil => trivial
  | cons φ l ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

/-- A disjunction of quantifier-free formulas is quantifier-free. -/
theorem quantifierFree_bigOr {l : List (Formula ν κ)}
    (h : ∀ φ ∈ l, φ.QuantifierFree) : (Formula.bigOr l).QuantifierFree := by
  induction l with
  | nil => trivial
  | cons φ l ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

/-- A conjunction of sentences of `C²[O]` is a sentence of `C²[O]`. -/
theorem bigAnd_mem_C2 (O : Set OrdSym) (l : List (Formula ν κ))
    (h : ∀ σ ∈ l, σ ∈ (C2 O : Set (Formula ν κ))) :
    Formula.bigAnd l ∈ (C2 O : Set (Formula ν κ)) := by
  refine ⟨?_, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
    obtain ⟨σ, hσ, hv⟩ := (freeVars_bigAnd l v).1 hv
    have h1 : σ.freeVars = ∅ := (h σ hσ).1
    rw [h1] at hv
    exact hv
  · rintro o ⟨s, t, hst⟩
    obtain ⟨σ, hσ, ha⟩ := (mem_atoms_bigAnd l _).1 hst
    exact (h σ hσ).2 ⟨s, t, ha⟩

/-- A conjunction of sentences of `FO²[O]` is a sentence of `FO²[O]`. -/
theorem bigAnd_mem_FO2 (O : Set OrdSym) (l : List (Formula ν κ))
    (h : ∀ σ ∈ l, σ ∈ (FO2 O : Set (Formula ν κ))) :
    Formula.bigAnd l ∈ (FO2 O : Set (Formula ν κ)) :=
  ⟨bigAnd_mem_C2 O l fun σ hσ => (h σ hσ).1,
    (countingFree_bigAnd l).2 fun σ hσ => (h σ hσ).2⟩

/-! ### Congruence of truth -/

/-- A formula has the same truth value in two structures on one domain, under every
assignment, if each of its atoms has the same truth value in both under every assignment. -/
theorem sat_congr_atoms (𝔄 𝔅 : Struct ν κ A) :
    ∀ (φ : Formula ν κ), (∀ a ∈ φ.atoms, ∀ g, 𝔄.HoldsAtom g a ↔ 𝔅.HoldsAtom g a) →
      ∀ g, (𝔄.Sat g φ ↔ 𝔅.Sat g φ)
  | .verum, _, g => by simp [Struct.Sat]
  | .atom a, h, g => by
      simp only [Struct.Sat]; exact h a (by simp [Formula.atoms]) g
  | .neg φ, h, g => by
      simp only [Struct.Sat]
      rw [sat_congr_atoms 𝔄 𝔅 φ (fun a ha => h a (by simpa [Formula.atoms] using ha)) g]
  | .and φ ψ, h, g => by
      simp only [Struct.Sat]
      rw [sat_congr_atoms 𝔄 𝔅 φ (fun a ha => h a (by simp [Formula.atoms, ha])) g,
        sat_congr_atoms 𝔄 𝔅 ψ (fun a ha => h a (by simp [Formula.atoms, ha])) g]
  | .or φ ψ, h, g => by
      simp only [Struct.Sat]
      rw [sat_congr_atoms 𝔄 𝔅 φ (fun a ha => h a (by simp [Formula.atoms, ha])) g,
        sat_congr_atoms 𝔄 𝔅 ψ (fun a ha => h a (by simp [Formula.atoms, ha])) g]
  | .ex v φ, h, g => by
      simp only [Struct.Sat]
      exact exists_congr fun b =>
        sat_congr_atoms 𝔄 𝔅 φ (fun a ha => h a (by simpa [Formula.atoms] using ha)) _
  | .all v φ, h, g => by
      simp only [Struct.Sat]
      exact forall_congr' fun b =>
        sat_congr_atoms 𝔄 𝔅 φ (fun a ha => h a (by simpa [Formula.atoms] using ha)) _
  | .exGe n v φ, h, g => by
      simp only [Struct.Sat]
      exact exists_congr fun s => and_congr Iff.rfl (forall₂_congr fun b _ =>
        sat_congr_atoms 𝔄 𝔅 φ (fun a ha => h a (by simpa [Formula.atoms] using ha)) _)

/-- A term has the same value under two assignments that agree on its variables. -/
theorem term_val_congr (𝔄 : Struct ν κ A) (g g' : Var → A) (t : Term κ)
    (h : ∀ v ∈ t.vars, g v = g' v) : 𝔄.val g t = 𝔄.val g' t := by
  cases t with
  | var v => exact h v (by simp [Term.vars])
  | const c => rfl

/-- A formula has the same truth value under two assignments that agree on its free
variables. -/
theorem sat_congr_asg (𝔄 : Struct ν κ A) :
    ∀ (φ : Formula ν κ) (g g' : Var → A), (∀ v ∈ φ.freeVars, g v = g' v) →
      (𝔄.Sat g φ ↔ 𝔄.Sat g' φ)
  | .verum, _, _, _ => by simp [Struct.Sat]
  | .atom a, g, g', h => by
      have ht : ∀ t ∈ a.terms, 𝔄.val g t = 𝔄.val g' t := fun t ht =>
        term_val_congr 𝔄 g g' t fun v hv => h v (by
          simp only [Formula.freeVars, Atom.vars]; exact ⟨t, ht, hv⟩)
      cases a with
      | eq s t =>
          simp only [Struct.Sat, Struct.HoldsAtom]
          rw [ht s (by simp [Atom.terms]), ht t (by simp [Atom.terms])]
      | ord o s t =>
          simp only [Struct.Sat, Struct.HoldsAtom]
          rw [ht s (by simp [Atom.terms]), ht t (by simp [Atom.terms])]
      | rel P ts =>
          simp only [Struct.Sat, Struct.HoldsAtom]
          rw [List.map_congr_left (fun t htm => ht t (by simpa [Atom.terms] using htm))]
  | .neg φ, g, g', h => by
      simp only [Struct.Sat]; rw [sat_congr_asg 𝔄 φ g g' (by simpa [Formula.freeVars] using h)]
  | .and φ ψ, g, g', h => by
      simp only [Struct.Sat]
      rw [sat_congr_asg 𝔄 φ g g' (fun v hv => h v (by simp [Formula.freeVars, hv])),
        sat_congr_asg 𝔄 ψ g g' (fun v hv => h v (by simp [Formula.freeVars, hv]))]
  | .or φ ψ, g, g', h => by
      simp only [Struct.Sat]
      rw [sat_congr_asg 𝔄 φ g g' (fun v hv => h v (by simp [Formula.freeVars, hv])),
        sat_congr_asg 𝔄 ψ g g' (fun v hv => h v (by simp [Formula.freeVars, hv]))]
  | .ex w φ, g, g', h => by
      simp only [Struct.Sat]
      refine exists_congr fun b => sat_congr_asg 𝔄 φ _ _ fun v hv => ?_
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [Function.update_of_ne hvw]
        exact h v (by simp [Formula.freeVars, hv, hvw])
  | .all w φ, g, g', h => by
      simp only [Struct.Sat]
      refine forall_congr' fun b => sat_congr_asg 𝔄 φ _ _ fun v hv => ?_
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [Function.update_of_ne hvw]
        exact h v (by simp [Formula.freeVars, hv, hvw])
  | .exGe n w φ, g, g', h => by
      simp only [Struct.Sat]
      refine exists_congr fun s => and_congr Iff.rfl (forall₂_congr fun b _ =>
        sat_congr_asg 𝔄 φ _ _ fun v hv => ?_)
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [Function.update_of_ne hvw]
        exact h v (by simp [Formula.freeVars, hv, hvw])

/-- A quantifier-free formula has the same truth value in two structures, under two
assignments, if each of its atoms has. -/
theorem qf_sat_congr {B C : Type} (𝔅 : Struct ν κ B) (ℭ : Struct ν κ C) (g : Var → B)
    (g' : Var → C) (ψ : Formula ν κ) (hψ : ψ.QuantifierFree)
    (h : ∀ α ∈ ψ.atoms, 𝔅.HoldsAtom g α ↔ ℭ.HoldsAtom g' α) : 𝔅.Sat g ψ ↔ ℭ.Sat g' ψ := by
  induction ψ with
  | verum => simp only [Struct.Sat]
  | atom α =>
    simp only [Struct.Sat]
    exact h α rfl
  | neg φ ih =>
    simp only [Struct.Sat]
    exact not_congr (ih hψ h)
  | and φ ψ ih1 ih2 =>
    simp only [Struct.Sat]
    exact and_congr (ih1 hψ.1 fun α hα => h α (Or.inl hα))
      (ih2 hψ.2 fun α hα => h α (Or.inr hα))
  | or φ ψ ih1 ih2 =>
    simp only [Struct.Sat]
    exact or_congr (ih1 hψ.1 fun α hα => h α (Or.inl hα))
      (ih2 hψ.2 fun α hα => h α (Or.inr hα))
  | ex v φ _ => exact hψ.elim
  | all v φ _ => exact hψ.elim
  | exGe k v φ _ => exact hψ.elim

/-! ### Atoms of a formula -/

/-- The atoms of a formula, in order. -/
def atomList : Formula ν κ → List (Atom ν κ)
  | .verum => []
  | .atom a => [a]
  | .neg φ => atomList φ
  | .and φ ψ => atomList φ ++ atomList ψ
  | .or φ ψ => atomList φ ++ atomList ψ
  | .ex _ φ => atomList φ
  | .all _ φ => atomList φ
  | .exGe _ _ φ => atomList φ

/-- An atom is in the list of atoms of a formula exactly when it occurs in it. -/
theorem mem_atomList (φ : Formula ν κ) (a : Atom ν κ) : a ∈ atomList φ ↔ a ∈ φ.atoms := by
  induction φ <;> simp [atomList, Formula.atoms, *]

/-- An atom of a formula whose distinguished symbols lie in `O` is an atom over the signature
of the formula, in any variables. -/
theorem atom_in_sig {O : Set OrdSym} {φ : Formula ν κ} (hO : φ.ordSyms ⊆ O) {α : Atom ν κ}
    (hα : α ∈ φ.atoms) : α ∈ sigAtoms O φ Set.univ := by
  refine ⟨?_, fun c hc => ⟨α, hα, hc⟩, Set.subset_univ _⟩
  cases α with
  | eq s t => trivial
  | ord o s t => exact hO ⟨s, t, hα⟩
  | rel P ts => exact ⟨ts, hα, rfl⟩

/-! ### Replacing constants by constants -/

section Renaming

open Lax238815.EqualConstants

/-- Replacing constants by constants keeps the variables of an atom. -/
theorem vars_renAtom (r : κ → κ) (a : Atom ν κ) : (renAtom r a).vars = a.vars := by
  have ht : ∀ t : Term κ, (renTerm r t).vars = t.vars := fun t => by cases t <;> rfl
  cases a <;> simp [renAtom, Atom.vars, Atom.terms, ht]

/-- Replacing constants by constants keeps the free variables. -/
theorem freeVars_ren (r : κ → κ) (φ : Formula ν κ) :
    (ren r φ).freeVars = φ.freeVars := by
  induction φ <;> simp [ren, Formula.freeVars, vars_renAtom, *]

/-- The atoms of `ren r φ` are the images under `renAtom r` of the atoms of `φ`. -/
theorem mem_atoms_ren (r : κ → κ) (φ : Formula ν κ) (b : Atom ν κ) :
    b ∈ (ren r φ).atoms ↔ ∃ a ∈ φ.atoms, renAtom r a = b := by
  induction φ with
  | verum => simp [ren, Formula.atoms]
  | atom a => simp [ren, Formula.atoms, eq_comm]
  | neg φ ih => simpa [ren, Formula.atoms] using ih
  | and φ ψ ih₁ ih₂ => simp [ren, Formula.atoms, ih₁, ih₂, or_and_right, exists_or]
  | or φ ψ ih₁ ih₂ => simp [ren, Formula.atoms, ih₁, ih₂, or_and_right, exists_or]
  | ex v φ ih => simpa [ren, Formula.atoms] using ih
  | all v φ ih => simpa [ren, Formula.atoms] using ih
  | exGe n v φ ih => simpa [ren, Formula.atoms] using ih

/-- `ren r φ` has no counting quantifiers exactly when `φ` has none. -/
theorem countingFree_ren (r : κ → κ) (φ : Formula ν κ) :
    (ren r φ).CountingFree ↔ φ.CountingFree := by
  induction φ <;> simp [ren, Formula.CountingFree, *]

/-- Replacing constants by constants keeps the size. -/
theorem size_ren (r : κ → κ) (φ : Formula ν κ) : (ren r φ).size = φ.size := by
  have ha : ∀ a : Atom ν κ, (renAtom r a).size = a.size := fun a => by
    cases a <;> simp [renAtom, Atom.size]
  induction φ <;> simp [ren, Formula.size, *]

end Renaming

/-! ### Numbering the names -/

section Numbering

open Lax238815.SentenceCodes

/-- Numbering keeps the variables of an atom. -/
theorem vars_numberAtom (f : ν → ℕ) (g : κ → ℕ) (a : Atom ν κ) :
    (numberAtom f g a).vars = a.vars := by
  have ht : ∀ t : Term κ, (numberTerm g t).vars = t.vars := fun t => by cases t <;> rfl
  cases a <;> simp [numberAtom, Atom.vars, Atom.terms, ht]

/-- Numbering keeps the free variables. -/
theorem freeVars_number (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ) :
    (number f g φ).freeVars = φ.freeVars := by
  induction φ <;> simp [number, Formula.freeVars, vars_numberAtom, *]

/-- The atoms of a numbered formula are the numbered atoms of the formula. -/
theorem mem_atoms_number (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ)
    (b : Atom ℕ ℕ) : b ∈ (number f g φ).atoms ↔ ∃ a ∈ φ.atoms, numberAtom f g a = b := by
  induction φ with
  | verum => simp [number, Formula.atoms]
  | atom a => simp [number, Formula.atoms, eq_comm]
  | neg φ ih => simpa [number, Formula.atoms] using ih
  | and φ ψ ih₁ ih₂ => simp [number, Formula.atoms, ih₁, ih₂, or_and_right, exists_or]
  | or φ ψ ih₁ ih₂ => simp [number, Formula.atoms, ih₁, ih₂, or_and_right, exists_or]
  | ex v φ ih => simpa [number, Formula.atoms] using ih
  | all v φ ih => simpa [number, Formula.atoms] using ih
  | exGe n v φ ih => simpa [number, Formula.atoms] using ih

/-- A numbered formula has no counting quantifiers exactly when the formula has none. -/
theorem countingFree_number (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ) :
    (number f g φ).CountingFree ↔ φ.CountingFree := by
  induction φ <;> simp [number, Formula.CountingFree, *]

/-- A numbered formula is quantifier-free exactly when the formula is. -/
theorem quantifierFree_number (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ) :
    (number f g φ).QuantifierFree ↔ φ.QuantifierFree := by
  induction φ <;> simp [number, Formula.QuantifierFree, *]

/-- Numbering keeps the size. -/
theorem size_number (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ) :
    (number f g φ).size = φ.size := by
  have ha : ∀ a : Atom ν κ, (numberAtom f g a).size = a.size := fun a => by
    cases a <;> simp [numberAtom, Atom.size]
  induction φ <;> simp [number, Formula.size, *]

/-- Numbering the constants of a term over the numbers by the identity keeps its value, in
two structures with the same constants. -/
theorem val_numberTerm (𝔄 : Struct ν ℕ A) (𝔅 : Struct ℕ ℕ A)
    (hc : 𝔅.const = 𝔄.const) (g : Var → A) (t : Term ℕ) :
    𝔅.val g (numberTerm id t) = 𝔄.val g t := by
  cases t <;> simp [numberTerm, Struct.val, hc]

/-- Numbering the predicates of a formula whose constants are already numbers keeps its
truth: `number f id φ` holds in `𝔅` exactly when `φ` holds in `𝔄`, under every assignment, if
the two structures have the same constants and distinguished symbols and `𝔅` reads `f P` as
`𝔄` reads `P`, for every predicate `P` of `φ`. -/
theorem sat_number (f : ν → ℕ) (𝔄 : Struct ν ℕ A) (𝔅 : Struct ℕ ℕ A)
    (hc : 𝔅.const = 𝔄.const) (ho : 𝔅.ord = 𝔄.ord) (φ : Formula ν ℕ)
    (hr : ∀ P ts, Atom.rel P ts ∈ φ.atoms → ∀ as : List A, 𝔅.rel (f P) as ↔ 𝔄.rel P as) :
    ∀ g, 𝔅.Sat g (number f id φ) ↔ 𝔄.Sat g φ := by
  have hv := val_numberTerm 𝔄 𝔅 hc
  induction φ with
  | verum => intro g; simp [number, Struct.Sat]
  | atom a =>
    intro g
    cases a with
    | eq s t => simp [number, numberAtom, Struct.Sat, Struct.HoldsAtom, hv]
    | ord o s t => simp [number, numberAtom, Struct.Sat, Struct.HoldsAtom, hv, ho]
    | rel P ts =>
      have h := hr P ts (by simp [Formula.atoms]) (ts.map (𝔄.val g))
      have hm : (ts.map (numberTerm id)).map (𝔅.val g) = ts.map (𝔄.val g) := by
        rw [List.map_map]
        exact List.map_congr_left fun t _ => hv g t
      simp only [number, numberAtom, Struct.Sat, Struct.HoldsAtom, hm]
      exact h
  | neg φ ih =>
    intro g
    simp only [number, Struct.Sat, ih hr]
  | and φ ψ ih₁ ih₂ =>
    intro g
    simp only [number, Struct.Sat,
      ih₁ (fun P ts h => hr P ts (Or.inl h)), ih₂ (fun P ts h => hr P ts (Or.inr h))]
  | or φ ψ ih₁ ih₂ =>
    intro g
    simp only [number, Struct.Sat,
      ih₁ (fun P ts h => hr P ts (Or.inl h)), ih₂ (fun P ts h => hr P ts (Or.inr h))]
  | ex v φ ih =>
    intro g
    simp only [number, Struct.Sat, ih hr]
  | all v φ ih =>
    intro g
    simp only [number, Struct.Sat, ih hr]
  | exGe n v φ ih =>
    intro g
    simp only [number, Struct.Sat, ih hr]

end Numbering

/-! ### Removing predicates of arity `0` or at least `3`, and eliminating constants -/

section ArityAndConstants

open Lax238815.ArityReduction Lax238815.ConstantElimination

/-- The identity substitution leaves atoms alone. -/
theorem substAtom_var (γ : Atom ν κ) : substAtom Term.var γ = γ := by
  have ht : ∀ t : Term κ, substTerm Term.var t = t := fun t => by cases t <;> rfl
  cases γ with
  | eq s t => simp [substAtom, ht]
  | ord o s t => simp [substAtom, ht]
  | rel R ts =>
      simp only [substAtom]
      congr 1
      exact (List.map_congr_left fun t _ => ht t).trans (List.map_id ts)

/-- The atoms of `φ̂` are the atoms of the images of the atoms of `φ`. -/
theorem mem_atoms_hat (φ : Formula ν κ) (b : Atom (ν ⊕ Atom ν κ) κ) :
    b ∈ (hat φ).atoms ↔ ∃ a ∈ φ.atoms, b ∈ (hatAtom a).atoms := by
  induction φ with
  | verum => simp [hat, Formula.atoms]
  | atom a => simp [hat, Formula.atoms]
  | neg φ ih => simpa [hat, Formula.atoms] using ih
  | and φ ψ ih₁ ih₂ => simp [hat, Formula.atoms, ih₁, ih₂, or_and_right, exists_or]
  | or φ ψ ih₁ ih₂ => simp [hat, Formula.atoms, ih₁, ih₂, or_and_right, exists_or]
  | ex v φ ih => simpa [hat, Formula.atoms] using ih
  | all v φ ih => simpa [hat, Formula.atoms] using ih
  | exGe n v φ ih => simpa [hat, Formula.atoms] using ih

/-- Every atom `b` of `hatAtom a` is `a` itself over the new names, when `a` is an equality,
an order atom or a predicate atom of arity `1` or `2`, and is `P_a(x, y)` when `a` is a
predicate atom of arity `0` or at least `3`. -/
theorem atoms_hatAtom (a : Atom ν κ) (b : Atom (ν ⊕ Atom ν κ) κ)
    (hb : b ∈ (hatAtom a).atoms) :
    (∃ s t, a = Atom.eq s t ∧ b = Atom.eq s t) ∨
    (∃ o s t, a = Atom.ord o s t ∧ b = Atom.ord o s t) ∨
    (∃ R ts, a = Atom.rel R ts ∧ ¬ (ts.length = 0 ∨ 3 ≤ ts.length) ∧
      b = Atom.rel (Sum.inl R) ts) ∨
    (∃ R ts, a = Atom.rel R ts ∧ (ts.length = 0 ∨ 3 ≤ ts.length) ∧
      b = Atom.rel (Sum.inr a) [Term.x, Term.y]) := by
  cases a with
  | eq s t =>
      simp only [hatAtom, Formula.atoms, Set.mem_singleton_iff] at hb
      exact Or.inl ⟨s, t, rfl, hb⟩
  | ord o s t =>
      simp only [hatAtom, Formula.atoms, Set.mem_singleton_iff] at hb
      exact Or.inr (Or.inl ⟨o, s, t, rfl, hb⟩)
  | rel R ts =>
      by_cases h : ts.length = 0 ∨ 3 ≤ ts.length
      · simp only [hatAtom, if_pos h, fresh, Formula.rel, Formula.atoms,
          Set.mem_singleton_iff] at hb
        exact Or.inr (Or.inr (Or.inr ⟨R, ts, rfl, h, hb⟩))
      · simp only [hatAtom, if_neg h, Formula.rel, Formula.atoms, Set.mem_singleton_iff] at hb
        exact Or.inr (Or.inr (Or.inl ⟨R, ts, rfl, h, hb⟩))

/-- The terms of `replAtom c u γ` are the terms of `γ` with `c` replaced by `u`. -/
theorem terms_replAtom [DecidableEq κ] (c : κ) (u : Var) (γ : Atom ν κ) :
    (replAtom c u γ).terms = γ.terms.map (replTerm c u) := by
  cases γ <;> rfl

end ArityAndConstants

/-! ### Sizes -/

/-- A conjunction of `n` formulas of size at most `k` has size at most `1 + n (k + 1)`. -/
theorem size_bigAnd_le (l : List (Formula ν κ)) (k : ℕ)
    (h : ∀ φ ∈ l, φ.size ≤ k) : (Formula.bigAnd l).size ≤ 1 + l.length * (k + 1) := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.size]
  | cons φ l ih =>
      have h₁ := h φ (by simp)
      have h₂ := ih fun ψ hψ => h ψ (by simp [hψ])
      simp only [Formula.bigAnd, Formula.size, List.length_cons]
      nlinarith

/-- A disjunction of `n` formulas of size at most `k` has size at most `2 + n (k + 1)`. -/
theorem size_bigOr_le (l : List (Formula ν κ)) (k : ℕ)
    (h : ∀ φ ∈ l, φ.size ≤ k) : (Formula.bigOr l).size ≤ 2 + l.length * (k + 1) := by
  induction l with
  | nil => simp [Formula.bigOr, Formula.size]
  | cons φ l ih =>
      have h₁ := h φ (by simp)
      have h₂ := ih fun ψ hψ => h ψ (by simp [hψ])
      simp only [Formula.bigOr, Formula.size, List.length_cons]
      nlinarith

/-- The size of an equivalence. -/
theorem size_iff (φ ψ : Formula ν κ) :
    (Formula.iff φ ψ).size = 5 + 2 * φ.size + 2 * ψ.size := by
  simp only [Formula.iff, Formula.imp, Formula.size]
  omega

/-- The atom `P(t)` has size `2`. -/
theorem size_unary {α : Type} (P : Name α) (t : Term Empty) :
    (unary P t).size = 2 := rfl

/-- Every atom has size at least `1`. -/
theorem one_le_atom_size (a : Atom ν κ) : 1 ≤ a.size := by
  cases a <;> simp [Atom.size]

/-- Every formula has size at least `1`. -/
theorem one_le_size (φ : Formula ν κ) : 1 ≤ φ.size := by
  cases φ with
  | atom b => simpa [Formula.size] using one_le_atom_size b
  | _ => simp only [Formula.size]; omega

/-- A formula has at most as many atoms as its size. -/
theorem length_atomList (φ : Formula ν κ) : (atomList φ).length ≤ φ.size := by
  induction φ with
  | verum => simp [atomList]
  | atom b => simpa [atomList, Formula.size] using one_le_atom_size b
  | neg φ ih => simp only [atomList, Formula.size]; omega
  | and φ ψ ih₁ ih₂ => simp only [atomList, Formula.size, List.length_append]; omega
  | or φ ψ ih₁ ih₂ => simp only [atomList, Formula.size, List.length_append]; omega
  | ex v φ ih => simp only [atomList, Formula.size]; omega
  | all v φ ih => simp only [atomList, Formula.size]; omega
  | exGe n v φ ih => simp only [atomList, Formula.size]; omega

/-! ### Linear orders -/

/-- The strict part of a linear order is transitive. -/
theorem strict_trans {le : A → A → Prop} (hle : IsLinOrd le)
    {a b c : A} (hab : strict le a b) (hbc : strict le b c) : strict le a c :=
  ⟨hle.trans a b c hab.1 hbc.1, fun hca => hab.2 (hle.trans b c a hbc.1 hca)⟩

/-- An element has at most one successor in a linear order. -/
theorem succ_unique {le : A → A → Prop} (hle : IsLinOrd le)
    {a b c : A} (hb : succOf le a b) (hc : succOf le a c) : b = c := by
  by_contra hne
  rcases hle.total b c with h | h
  · exact hc.2 ⟨b, hb.1, h, fun h' => hne (hle.antisymm b c h h')⟩
  · exact hb.2 ⟨c, hc.1, h, fun h' => hne (hle.antisymm b c h' h)⟩

/-- An element has at most one predecessor in a linear order. -/
theorem pred_unique {le : A → A → Prop} (hle : IsLinOrd le)
    {a b c : A} (ha : succOf le a c) (hb : succOf le b c) : a = b := by
  by_contra hne
  rcases hle.total a b with h | h
  · exact ha.2 ⟨b, ⟨h, fun h' => hne (hle.antisymm a b h h')⟩, hb.1⟩
  · exact hb.2 ⟨a, ⟨h, fun h' => hne (hle.antisymm a b h' h)⟩, ha.1⟩

/-! ### Lists -/

/-- The flattened list is at most as long as the number of pieces times a bound on their
lengths. -/
theorem length_flatMap_le {α β : Type} (f : α → List β) (L : List α) (B : ℕ)
    (h : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons b L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h b (by simp)
      have h2 := ih fun a ha => h a (by simp [ha])
      omega

end Lax238815Proofs.FormulaFacts
