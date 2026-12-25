import Lax238815.SwapFormulas

set_option linter.unusedVariables.analyzeTactics true

/-!
# The formulas for the swapped order and successor

The formulas `θ_⪯` and `θ_S` are quantifier-free, and replacing in `φ` every atom `s ⪯ t` by
`θ_⪯(s, t)` and every atom `S(s, t)` by `θ_S(s, t)` keeps `φ` a sentence of the same logic
and multiplies its size by at most a constant. The paper states the three facts in the running
text of Section 4 without proof.
The evident argument: each is read off the two displayed formulas, which have no quantifiers,
the free variables of the terms they are applied to, the distinguished symbol of the atom they
replace, and constant size.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.SwapFormulas

/-- Paper: "Once fresh constants c, d name the elements a, b, both relations become definable
by the following quantifier-free formulæ: θ_⪯(x, y) := (x ⪯ y ∧ ¬(x = c ∧ y = d)) ∨
(x = d ∧ y = c), θ_S(x, y) := (S(x, y) ∧ x, y ∉ {c, d}) ∨ (S(x, c) ∧ y = d) ∨
(x = d ∧ y = c) ∨ (x = c ∧ S(d, y)), where x, y ∉ {c, d} abbreviates four disequalities."
That the formulas define the swapped order and successor is Lax238815.SwapDefinable.
Paper uses: none -/
theorem SwapFormulas.step1 {ν κ : Type} (c d : κ) (s t : Term κ) :
    (thetaLe (ν := ν) c d s t).QuantifierFree ∧ (thetaS (ν := ν) c d s t).QuantifierFree := by
  constructor
  · simp [thetaLe, Formula.QuantifierFree, Formula.le, Formula.eq]
  · simp [thetaS, notIn, Formula.QuantifierFree, Formula.succ, Formula.eq]

/-- The replacement of an atom: `θ_⪯(s, t)` for `s ⪯₁ t`, `θ_S(s, t)` for `S₁(s, t)`, and
the atom itself otherwise. -/
theorem SwapFormulas.replace_atom {ν κ : Type} (c d : κ) (a : Atom ν κ) :
    (∃ s t, a = .ord (.le 1) s t ∧ replace c d (.atom a) = thetaLe c d s t) ∨
    (∃ s t, a = .ord (.succ 1) s t ∧ replace c d (.atom a) = thetaS c d s t) ∨
    replace c d (.atom a) = .atom a := by
  rcases a with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
  · exact Or.inr (Or.inr rfl)
  · rcases o with i | i
    · by_cases hi : i = 1
      · subst hi
        exact Or.inl ⟨s, t, rfl, rfl⟩
      · refine Or.inr (Or.inr ?_)
        rw [replace]
        · intro s' t' h
          injection h with h1
          injection h1 with h1
          exact hi h1
        · intro s' t' h
          injection h with h1
          injection h1
    · by_cases hi : i = 1
      · subst hi
        exact Or.inr (Or.inl ⟨s, t, rfl, rfl⟩)
      · refine Or.inr (Or.inr ?_)
        rw [replace]
        · intro s' t' h
          injection h with h1
          injection h1
        · intro s' t' h
          injection h with h1
          injection h1 with h1
          exact hi h1
  · exact Or.inr (Or.inr rfl)

/-- The variables of an atom `s ⪯ᵢ t` or `Sᵢ(s, t)` are those of `s` and `t`. -/
theorem SwapFormulas.vars_ord {ν κ : Type} (o : OrdSym) (s t : Term κ) :
    (Atom.ord (ν := ν) o s t).vars = s.vars ∪ t.vars := by
  ext v
  simp [Atom.vars, Atom.terms]

/-- The variables of an atom `s = t` are those of `s` and `t`. -/
theorem SwapFormulas.vars_eq {ν κ : Type} (s t : Term κ) :
    (Atom.eq (ν := ν) s t).vars = s.vars ∪ t.vars := by
  ext v
  simp [Atom.vars, Atom.terms]

/-- The free variables of `θ_⪯(s, t)` are the variables of `s` and `t`. -/
theorem SwapFormulas.freeVars_thetaLe {ν κ : Type} (c d : κ) (s t : Term κ) :
    (thetaLe (ν := ν) c d s t).freeVars = s.vars ∪ t.vars := by
  ext v
  simp [thetaLe, Formula.freeVars, Formula.le, Formula.eq, vars_ord, vars_eq, Term.vars]

/-- The free variables of `θ_S(s, t)` are the variables of `s` and `t`. -/
theorem SwapFormulas.freeVars_thetaS {ν κ : Type} (c d : κ) (s t : Term κ) :
    (thetaS (ν := ν) c d s t).freeVars = s.vars ∪ t.vars := by
  ext v
  simp [thetaS, notIn, Formula.freeVars, Formula.succ, Formula.eq, vars_ord, vars_eq, Term.vars]

/-- The replacement keeps the free variables. -/
theorem SwapFormulas.freeVars_replace {ν κ : Type} (c d : κ) (φ : Formula ν κ) :
    (replace c d φ).freeVars = φ.freeVars := by
  induction φ with
  | verum => rfl
  | atom a =>
    rcases replace_atom c d a with ⟨s, t, rfl, h⟩ | ⟨s, t, rfl, h⟩ | h
    · rw [h, freeVars_thetaLe, Formula.freeVars, vars_ord]
    · rw [h, freeVars_thetaS, Formula.freeVars, vars_ord]
    · rw [h]
  | neg φ ih => simpa [replace, Formula.freeVars] using ih
  | and φ ψ ihφ ihψ => simp [replace, Formula.freeVars, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [replace, Formula.freeVars, ihφ, ihψ]
  | ex v φ ih => simp [replace, Formula.freeVars, ih]
  | all v φ ih => simp [replace, Formula.freeVars, ih]
  | exGe n v φ ih => simp [replace, Formula.freeVars, ih]

/-- The only distinguished symbol of `θ_⪯(s, t)` is `⪯₁`. -/
theorem SwapFormulas.atoms_thetaLe {ν κ : Type} (c d : κ) (s t : Term κ) (o : OrdSym)
    (s' t' : Term κ) (h : Atom.ord o s' t' ∈ (thetaLe (ν := ν) c d s t).atoms) :
    o = .le 1 := by
  simp [thetaLe, Formula.atoms, Formula.le, Formula.eq] at h
  exact h.1

/-- The only distinguished symbol of `θ_S(s, t)` is `S₁`. -/
theorem SwapFormulas.atoms_thetaS {ν κ : Type} (c d : κ) (s t : Term κ) (o : OrdSym)
    (s' t' : Term κ) (h : Atom.ord o s' t' ∈ (thetaS (ν := ν) c d s t).atoms) :
    o = .succ 1 := by
  simp [thetaS, notIn, Formula.atoms, Formula.succ, Formula.eq] at h
  rcases h with h | h | h
  all_goals exact h.1

/-- The replacement brings in no new distinguished symbol. -/
theorem SwapFormulas.ordSyms_replace {ν κ : Type} (c d : κ) (φ : Formula ν κ) :
    (replace c d φ).ordSyms ⊆ φ.ordSyms := by
  have key : ∀ (o : OrdSym) (s' t' : Term κ), Atom.ord o s' t' ∈ (replace c d φ).atoms →
      ∃ s t, Atom.ord o s t ∈ φ.atoms := by
    induction φ with
    | verum =>
      intro o s' t' h
      exact absurd h (by simp [replace, Formula.atoms])
    | atom a =>
      intro o s' t' h
      rcases replace_atom c d a with ⟨s, t, rfl, hr⟩ | ⟨s, t, rfl, hr⟩ | hr
      · rw [hr] at h
        rw [atoms_thetaLe c d s t o s' t' h]
        exact ⟨s, t, rfl⟩
      · rw [hr] at h
        rw [atoms_thetaS c d s t o s' t' h]
        exact ⟨s, t, rfl⟩
      · rw [hr] at h
        exact ⟨s', t', h⟩
    | neg _ ih => exact ih
    | and φ ψ ihφ ihψ =>
      intro o s' t' h
      rcases h with h | h
      · obtain ⟨s, t, hst⟩ := ihφ o s' t' h
        exact ⟨s, t, Or.inl hst⟩
      · obtain ⟨s, t, hst⟩ := ihψ o s' t' h
        exact ⟨s, t, Or.inr hst⟩
    | or φ ψ ihφ ihψ =>
      intro o s' t' h
      rcases h with h | h
      · obtain ⟨s, t, hst⟩ := ihφ o s' t' h
        exact ⟨s, t, Or.inl hst⟩
      · obtain ⟨s, t, hst⟩ := ihψ o s' t' h
        exact ⟨s, t, Or.inr hst⟩
    | ex _ _ ih => exact ih
    | all _ _ ih => exact ih
    | exGe _ _ _ ih => exact ih
  rintro o ⟨s', t', h⟩
  exact key o s' t' h

/-- The replacement brings in no counting quantifier. -/
theorem SwapFormulas.countingFree_replace {ν κ : Type} (c d : κ) (φ : Formula ν κ)
    (hφ : φ.CountingFree) : (replace c d φ).CountingFree := by
  induction φ with
  | verum => trivial
  | atom a =>
    rcases replace_atom c d a with ⟨s, t, rfl, h⟩ | ⟨s, t, rfl, h⟩ | h
    · rw [h]
      simp [thetaLe, Formula.CountingFree, Formula.le, Formula.eq]
    · rw [h]
      simp [thetaS, notIn, Formula.CountingFree, Formula.succ, Formula.eq]
    · rw [h]
      trivial
  | neg φ ih => exact ih hφ
  | and φ ψ ihφ ihψ => exact ⟨ihφ hφ.1, ihψ hφ.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ hφ.1, ihψ hφ.2⟩
  | ex v φ ih => exact ih hφ
  | all v φ ih => exact ih hφ
  | exGe _ _ _ _ => exact hφ.elim

/-- Paper: "Replacing in φ every atom t ⪯ t' by θ_⪯(t, t') and every S(t, t') by θ_S(t, t')
yields an FO²-sentence φ[⪯/θ_⪯, S/θ_S]"
The paper speaks of FO²; the step also gives the C² clause and holds for every set O.
Paper uses: none -/
theorem SwapFormulas.step2 {ν κ : Type} (O : Set OrdSym) (c d : κ) (φ : Formula ν κ) :
    (φ ∈ (C2 O : Set (Formula ν κ)) → replace c d φ ∈ (C2 O : Set (Formula ν κ))) ∧
    (φ ∈ (FO2 O : Set (Formula ν κ)) → replace c d φ ∈ (FO2 O : Set (Formula ν κ))) := by
  have hC2 : φ ∈ (C2 O : Set (Formula ν κ)) →
      replace c d φ ∈ (C2 O : Set (Formula ν κ)) := by
    rintro ⟨hsent, hord⟩
    refine ⟨?_, (ordSyms_replace c d φ).trans hord⟩
    unfold Formula.IsSentence at hsent ⊢
    rw [freeVars_replace, hsent]
  exact ⟨hC2, fun h => ⟨hC2 h.1, countingFree_replace c d φ h.2⟩⟩

/-- The replacement multiplies the size by at most `16`: the formulas `θ_⪯(s, t)` and
`θ_S(s, t)` have sizes `20` and `47`, and the atom they replace has size `3`. -/
theorem SwapFormulas.size_replace {ν κ : Type} (c d : κ) (φ : Formula ν κ) :
    (replace c d φ).size ≤ 16 * φ.size := by
  induction φ with
  | verum => simp [replace, Formula.size]
  | atom a =>
    rcases replace_atom c d a with ⟨s, t, rfl, h⟩ | ⟨s, t, rfl, h⟩ | h
    · rw [h]
      simp [thetaLe, Formula.size, Formula.le, Formula.eq, Atom.size]
    · rw [h]
      simp [thetaS, notIn, Formula.size, Formula.succ, Formula.eq, Atom.size]
    · rw [h]
      omega
  | neg φ ih =>
    simp only [replace, Formula.size]
    omega
  | and φ ψ ihφ ihψ =>
    simp only [replace, Formula.size]
    omega
  | or φ ψ ihφ ihψ =>
    simp only [replace, Formula.size]
    omega
  | ex v φ ih =>
    simp only [replace, Formula.size]
    omega
  | all v φ ih =>
    simp only [replace, Formula.size]
    omega
  | exGe n v φ ih =>
    simp only [replace, Formula.size]
    omega

/-- Paper: "Replacing in φ every atom t ⪯ t' by θ_⪯(t, t') and every S(t, t') by θ_S(t, t')
yields an FO²-sentence φ[⪯/θ_⪯, S/θ_S] of size O(|φ|)."
That the result is a sentence of the same logic is step 2.
Paper uses: none -/
theorem SwapFormulas.step3 :
    ∃ c₀ : ℕ, ∀ {ν κ : Type} (c d : κ) (φ : Formula ν κ),
      (replace c d φ).size ≤ c₀ * φ.size := by
  exact ⟨16, fun c d φ => size_replace c d φ⟩

/--
---
conclusion: Lax238815.SwapFormulas.theta_quantifier_free
---
The paper states this without proof.
The evident argument: the two displayed formulas are built from atoms by Boolean connectives
alone.
-/
theorem SwapFormulas.theta_quantifier_free {ν κ : Type} (c d : κ) (s t : Term κ) :
    (thetaLe (ν := ν) c d s t).QuantifierFree ∧ (thetaS (ν := ν) c d s t).QuantifierFree := by
  -- paper: "Once fresh constants c, d name the elements a, b, both relations become definable
  -- by the following quantifier-free formulæ: θ_⪯(x, y) := …, θ_S(x, y) := …, where
  -- x, y ∉ {c, d} abbreviates four disequalities."
  have h := Lax238815Proofs.SwapFormulas.step1 (ν := ν) c d s t
  exact h

/--
---
conclusion: Lax238815.SwapFormulas.replace_sentence
---
The paper states this without proof, for FO².
The evident argument: the formulas put in place of an atom have its variables, its
distinguished symbol, and no quantifiers. The same argument gives the C² clause and works for
every set O.
-/
theorem SwapFormulas.replace_sentence {ν κ : Type} (O : Set OrdSym) (c d : κ)
    (φ : Formula ν κ) :
    (φ ∈ (C2 O : Set (Formula ν κ)) → replace c d φ ∈ (C2 O : Set (Formula ν κ))) ∧
    (φ ∈ (FO2 O : Set (Formula ν κ)) → replace c d φ ∈ (FO2 O : Set (Formula ν κ))) := by
  -- paper: "Replacing in φ every atom t ⪯ t' by θ_⪯(t, t') and every S(t, t') by θ_S(t, t')
  -- yields an FO²-sentence φ[⪯/θ_⪯, S/θ_S]"
  have h := Lax238815Proofs.SwapFormulas.step2 O c d φ
  exact h

/--
---
conclusion: Lax238815.SwapFormulas.replace_size
---
The paper states the size bound `O(|φ|)` without proof.
The evident argument: each atom is replaced by a formula of constant size.
-/
theorem SwapFormulas :
    ∃ c₀ : ℕ, ∀ {ν κ : Type} (c d : κ) (φ : Formula ν κ),
      (replace c d φ).size ≤ c₀ * φ.size := by
  -- paper: "Replacing in φ every atom t ⪯ t' by θ_⪯(t, t') and every S(t, t') by θ_S(t, t')
  -- yields an FO²-sentence φ[⪯/θ_⪯, S/θ_S] of size O(|φ|)."
  have h := Lax238815Proofs.SwapFormulas.step3
  exact h

end Lax238815Proofs
