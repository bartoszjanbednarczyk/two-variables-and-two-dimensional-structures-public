import Mathlib.Tactic
import Lax238815.Pullback

set_option linter.unusedVariables.analyzeTactics true

/-!
# Universal sentences pull back along tree homomorphisms

Let `h` be a tree homomorphism into `𝔅`, let `𝔅'` be the expansion of `𝔅` by unary predicates
`P`, and let `𝔄'` be the expansion of the configuration tree by their preimages under `h`.
Then every universal equality-free sentence that holds in `𝔅'` and uses `↓⁺` only negatively
holds in `𝔄'`.

The paper's proof is an induction on a formula `θ` of this kind in negation normal form: if
`θ` holds in `𝔅'` under `h ∘ ν`, then it holds in `𝔄'` under `ν`. Unary literals have the same
truth value on both sides, a literal `¬(t ↓⁺ t')` transfers since `h` preserves `↓⁺`,
conjunctions and disjunctions are immediate, and for `∀` the induction hypothesis is applied
to the assignments `ν[x ↦ a]`. Here the negation normal form is not built, so the induction
is on the formula together with a polarity.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.TreeHom Lax238815.UniversalSentences

/-- Not in the paper: the formula meant at polarity `pos`, which is `θ` if `pos` is `true` and
`¬θ` if `pos` is `false`. The negation normal form is not built: a claim of the paper about
the negation normal form of `θ`, or of `¬θ`, is stated about `signed pos θ`, which has the
same truth value.
Paper uses: none -/
def Pullback.signed {α : Type} (pos : Bool) (θ : Fm α) : Fm α :=
  match pos with
  | true => θ
  | false => .neg θ

/-- Not in the paper: the three conditions on the atoms of a formula (its predicates are in
`σ_enc ∪ σ_aux`, it has no distinguished symbols, it is equality-free) pass to every formula
whose atoms are among its atoms, such as its subformulas.
Paper uses: none -/
theorem Pullback.kind_of_atoms_subset {α : Type} (N : ℕ) (θ θ' : Fm α)
    (hsub : θ'.atoms ⊆ θ.atoms)
    (hsig : θ.preds ⊆ sigEnc N ∪ sigAux) (hord : θ.ordSyms = ∅) (he : EqualityFree θ) :
    θ'.preds ⊆ sigEnc N ∪ sigAux ∧ θ'.ordSyms = ∅ ∧ EqualityFree θ' := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨ts, hts, hlen⟩
    exact hsig ⟨ts, hsub hts, hlen⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro o ⟨s, t, hst⟩
    exact Set.eq_empty_iff_forall_notMem.mp hord o ⟨s, t, hsub hst⟩
  · intro s t hst
    exact he s t (hsub hst)

/-- Not in the paper: an atom over `σ_enc ∪ σ_aux` that is neither an equality nor an atom of
a distinguished symbol is `Q(t)` for a unary `Q` of `σ_enc`, or `P(t)` for `P` of `σ_aux`, or
`s ↓⁺ t`. These are the three kinds of literals that the paper's proof treats.
Paper uses: none -/
theorem Pullback.atom_cases {α : Type} (N : ℕ) (a : Atom (Name α) Empty)
    (hsig : (Formula.atom a).preds ⊆ sigEnc N ∪ sigAux)
    (hord : (Formula.atom a).ordSyms = ∅) (he : EqualityFree (Formula.atom a)) :
    (∃ Q t, IsEncUnary N Q ∧ a = Atom.rel Q [t]) ∨
      (∃ p t, a = Atom.rel (Name.aux p) [t]) ∨
      ∃ s t, a = Atom.rel Name.desc [s, t] := by
  cases a with
  | eq s t => exact absurd (Set.mem_singleton _) (he s t)
  | ord o s t =>
    exact absurd ⟨s, t, Set.mem_singleton _⟩ (Set.eq_empty_iff_forall_notMem.mp hord o)
  | rel Q ts =>
    have hmem : (Q, ts.length) ∈ (Formula.atom (Atom.rel Q ts) : Fm α).preds :=
      ⟨ts, Set.mem_singleton _, rfl⟩
    rcases hsig hmem with (⟨hQ, hlen⟩ | heq) | ⟨p, heq⟩
    · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact Or.inl ⟨Q, t, hQ, rfl⟩
    · obtain ⟨rfl, hlen⟩ := Prod.mk.inj heq
      obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hlen
      exact Or.inr (Or.inr ⟨s, t, rfl⟩)
    · obtain ⟨rfl, hlen⟩ := Prod.mk.inj heq
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact Or.inr (Or.inl ⟨p, t, rfl⟩)

/-- Paper: "Unary literals are preserved and reflected by h: those over σ_enc since h is a
tree homomorphism,"
Paper uses: none -/
theorem Pullback.step1 {α B : Type} (N : ℕ) (𝔅 : Struct (Name Empty) Empty B)
    (h : Cell N → B) (hh : IsTreeHom N 𝔅 h) (P : α → B → Prop)
    (Q : Name α) (hQ : IsEncUnary N Q) (t : Term Empty) (ν : Var → Cell N) :
    (expandBy 𝔅 P).Sat (h ∘ ν) (unary Q t) ↔
      (expandBy (configTree N) fun p c => P p (h c)).Sat ν (unary Q t) := by
  cases t with
  | const c => exact c.elim
  | var v =>
    cases Q with
    | D i => exact (hh.1 (.D i) hQ (ν v)).symm
    | C i => exact (hh.1 (.C i) hQ (ν v)).symm
    | L => exact (hh.1 .L hQ (ν v)).symm
    | desc => exact hQ.elim
    | aux p => exact hQ.elim

/-- Paper: "and those over σ_aux by the definition of 𝔄'."
Paper uses: none -/
theorem Pullback.step2 {α B : Type} (N : ℕ) (𝔅 : Struct (Name Empty) Empty B)
    (h : Cell N → B) (P : α → B → Prop) (p : α) (t : Term Empty) (ν : Var → Cell N) :
    (expandBy 𝔅 P).Sat (h ∘ ν) (unary (Name.aux p) t) ↔
      (expandBy (configTree N) fun p c => P p (h c)).Sat ν (unary (Name.aux p) t) := by
  cases t with
  | const c => exact c.elim
  | var v => exact Iff.rfl

/-- Paper: "Literals ¬(t ↓⁺ t') transfer since h preserves ↓⁺,"
Paper uses: none -/
theorem Pullback.step3 {α B : Type} (N : ℕ) (𝔅 : Struct (Name Empty) Empty B)
    (h : Cell N → B) (hh : IsTreeHom N 𝔅 h) (P : α → B → Prop)
    (s t : Term Empty) (ν : Var → Cell N) :
    (expandBy 𝔅 P).Sat (h ∘ ν) (.neg (desc s t)) →
      (expandBy (configTree N) fun p c => P p (h c)).Sat ν (.neg (desc s t)) := by
  cases s with
  | const c => exact c.elim
  | var u =>
    cases t with
    | const c => exact c.elim
    | var v => exact fun hB hA => hB (hh.2 (ν u) (ν v) hA)

/-- Paper: "Finally, if 𝔅' ⊨ ∀x θ [h ∘ ν], then 𝔅' ⊨ θ [h ∘ ν[x ↦ a]] for every a ∈ A,"
Paper uses: none -/
theorem Pullback.step4 {α B : Type} (N : ℕ) (𝔅' : Struct (Name α) Empty B)
    (h : Cell N → B) (v : Var) (θ : Fm α) (ν : Var → Cell N)
    (hB : 𝔅'.Sat (h ∘ ν) (.all v θ)) (a : Cell N) :
    𝔅'.Sat (h ∘ Function.update ν v a) θ := by
  rw [Function.comp_update]
  exact hB (h a)

/--
---
conclusion: Lax238815.Pullback.pullback
---
By induction on a formula `θ` of this kind and a polarity: if `θ` (at polarity `true`) or
`¬θ` (at polarity `false`) holds in `𝔅'` under `h ∘ ν`, then it holds in `𝔄'` under `ν`.
Unary literals have the same truth value on both sides, literals `¬(t ↓⁺ t')` transfer since
`h` preserves `↓⁺`, and for `∀` the induction hypothesis is applied to all `ν[x ↦ a]`.
-/
theorem Pullback {α B : Type} [Finite B] [Nonempty B] (N : ℕ)
    (𝔅 : Struct (Name Empty) Empty B) (h : Cell N → B) (hh : IsTreeHom N 𝔅 h)
    (P : α → B → Prop) (θ : Fm α) (_hθ : θ.IsSentence)
    (hsig : θ.preds ⊆ sigEnc N ∪ sigAux) (hord : θ.ordSyms = ∅)
    (hu : Universal θ) (he : EqualityFree θ) (hd : OnlyNegatively .desc θ) :
    (expandBy 𝔅 P).Models θ →
      (expandBy (configTree N) fun p c => P p (h c)).Models θ := by
  -- paper: "We show, by induction on a formula θ of this kind in negation normal form, that
  -- 𝔅' ⊨ θ[h ∘ ν] implies 𝔄' ⊨ θ[ν] for every assignment ν into A."
  -- not in the paper: the negation normal form is not built, so the claim is shown for `θ`
  -- at polarity `true` and for `¬θ` at polarity `false`
  have key : ∀ θ : Fm α, θ.preds ⊆ sigEnc N ∪ sigAux → θ.ordSyms = ∅ → EqualityFree θ →
      ∀ pos : Bool, NoExists pos θ → OnlyNegAt .desc pos θ → ∀ ν : Var → Cell N,
        (expandBy 𝔅 P).Sat (h ∘ ν) (Pullback.signed pos θ) →
          (expandBy (configTree N) fun p c => P p (h c)).Sat ν (Pullback.signed pos θ) := by
    intro θ
    induction θ with
    | verum =>
      -- not in the paper: `⊤` and `¬⊤` have the same truth value in all structures
      intro _ _ _ pos _ _ ν hB
      cases pos with
      | true => exact trivial
      | false => exact absurd trivial hB
    | atom a =>
      intro hsig hord he pos _ hd ν
      -- not in the paper: the literals of a formula of this kind are unary literals over
      -- `σ_enc`, unary literals over `σ_aux`, and literals of `↓⁺`
      rcases Lax238815Proofs.Pullback.atom_cases N a hsig hord he with
        ⟨Q, t, hQ, rfl⟩ | ⟨p, t, rfl⟩ | ⟨s, t, rfl⟩
      · -- paper: "Unary literals are preserved and reflected by h: those over σ_enc since h
        -- is a tree homomorphism,
        have h1 := Lax238815Proofs.Pullback.step1 N 𝔅 h hh P Q hQ t ν
        cases pos with
        | true => exact h1.mp
        | false => exact fun hB hA => hB (h1.mpr hA)
      · -- paper: and those over σ_aux by the definition of 𝔄'."
        have h2 := Lax238815Proofs.Pullback.step2 N 𝔅 h P p t ν
        cases pos with
        | true => exact h2.mp
        | false => exact fun hB hA => hB (h2.mpr hA)
      · -- `↓⁺` occurs only negatively, so an atom `s ↓⁺ t` is at polarity `false`
        obtain ⟨hpos, _⟩ := hd rfl
        subst hpos
        -- paper: "Literals ¬(t ↓⁺ t') transfer since h preserves ↓⁺,
        exact Lax238815Proofs.Pullback.step3 N 𝔅 h hh P s t ν
    | neg φ ih =>
      -- not in the paper: the negation normal form is not built; `¬φ` at a polarity is `φ`
      -- at the opposite polarity, and `¬¬φ` has the truth value of `φ`
      intro hsig hord he pos hu hd ν hB
      have hφ := ih hsig hord he (!pos) hu hd ν
      cases pos with
      | true => exact hφ hB
      | false => exact fun hA => hB fun hBφ => hA (hφ hBφ)
    | and φ ψ ihφ ihψ =>
      -- paper: and conjunctions and disjunctions are immediate."
      intro hsig hord he pos hu hd ν hB
      -- not in the paper: the conditions on the atoms pass from the formula to its two parts
      obtain ⟨hsigφ, hordφ, heφ⟩ := Lax238815Proofs.Pullback.kind_of_atoms_subset N
        (.and φ ψ) φ Set.subset_union_left hsig hord he
      obtain ⟨hsigψ, hordψ, heψ⟩ := Lax238815Proofs.Pullback.kind_of_atoms_subset N
        (.and φ ψ) ψ Set.subset_union_right hsig hord he
      have hφ := ihφ hsigφ hordφ heφ pos hu.1 hd.1 ν
      have hψ := ihψ hsigψ hordψ heψ pos hu.2 hd.2 ν
      cases pos with
      | true =>
        -- the conjunction `φ ∧ ψ`
        exact ⟨hφ hB.1, hψ hB.2⟩
      | false =>
        -- `¬(φ ∧ ψ)` is the disjunction `¬φ ∨ ¬ψ` in negation normal form
        rcases not_and_or.mp hB with hBφ | hBψ
        · exact fun hA => hφ hBφ hA.1
        · exact fun hA => hψ hBψ hA.2
    | or φ ψ ihφ ihψ =>
      -- paper: and conjunctions and disjunctions are immediate."
      intro hsig hord he pos hu hd ν hB
      -- not in the paper: the conditions on the atoms pass from the formula to its two parts
      obtain ⟨hsigφ, hordφ, heφ⟩ := Lax238815Proofs.Pullback.kind_of_atoms_subset N
        (.or φ ψ) φ Set.subset_union_left hsig hord he
      obtain ⟨hsigψ, hordψ, heψ⟩ := Lax238815Proofs.Pullback.kind_of_atoms_subset N
        (.or φ ψ) ψ Set.subset_union_right hsig hord he
      have hφ := ihφ hsigφ hordφ heφ pos hu.1 hd.1 ν
      have hψ := ihψ hsigψ hordψ heψ pos hu.2 hd.2 ν
      cases pos with
      | true =>
        -- the disjunction `φ ∨ ψ`
        rcases hB with hBφ | hBψ
        · exact Or.inl (hφ hBφ)
        · exact Or.inr (hψ hBψ)
      | false =>
        -- `¬(φ ∨ ψ)` is the conjunction `¬φ ∧ ¬ψ` in negation normal form
        obtain ⟨hBφ, hBψ⟩ := not_or.mp hB
        exact not_or.mpr ⟨hφ hBφ, hψ hBψ⟩
    | all v φ ih =>
      intro hsig hord he pos hu hd ν hB
      -- not in the paper: at polarity `false`, `¬∀v φ` is an `∃` in negation normal form,
      -- which a universal formula does not have
      obtain ⟨hpos, huφ⟩ := hu
      subst hpos
      -- paper: "Finally, if 𝔅' ⊨ ∀x θ [h ∘ ν], then 𝔅' ⊨ θ [h ∘ ν[x ↦ a]] for every a ∈ A,
      have hBa : ∀ a : Cell N, (expandBy 𝔅 P).Sat (h ∘ Function.update ν v a) φ :=
        Lax238815Proofs.Pullback.step4 N (expandBy 𝔅 P) h v φ ν hB
      -- paper: so 𝔄' ⊨ ∀x θ [ν] by induction."
      exact fun a => ih hsig hord he true huφ hd (Function.update ν v a) (hBa a)
    | ex v φ ih =>
      intro hsig hord he pos hu hd ν hB
      -- not in the paper: a quantifier `∃` of a universal formula is at polarity `false`,
      -- and `¬∃v φ` is `∀v ¬φ` in negation normal form
      obtain ⟨hpos, huφ⟩ := hu
      subst hpos
      have hB' : (expandBy 𝔅 P).Sat (h ∘ ν) (.all v (.neg φ)) := not_exists.mp hB
      -- paper: "Finally, if 𝔅' ⊨ ∀x θ [h ∘ ν], then 𝔅' ⊨ θ [h ∘ ν[x ↦ a]] for every a ∈ A,
      have hBa : ∀ a : Cell N, (expandBy 𝔅 P).Sat (h ∘ Function.update ν v a) (.neg φ) :=
        Lax238815Proofs.Pullback.step4 N (expandBy 𝔅 P) h v (.neg φ) ν hB'
      -- paper: so 𝔄' ⊨ ∀x θ [ν] by induction."
      exact not_exists.mpr fun a =>
        ih hsig hord he false huφ hd (Function.update ν v a) (hBa a)
    | exGe n v φ _ =>
      -- not in the paper: a formula with a counting quantifier is not universal
      intro _ _ _ pos hu
      exact False.elim hu
  -- not in the paper: the lemma is the claim for the sentence `θ` itself; `θ` holds in `𝔅'`
  -- under every assignment, in particular under `h ∘ ν`
  intro hB ν
  exact key θ hsig hord he true hu hd ν (hB (h ∘ ν))

end Lax238815Proofs
