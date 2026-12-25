import Mathlib.Tactic
import Mathlib.Data.Set.Finite.List
import Lax238815.Runs
import Lax238815.Normalisation
import Lax238815.RunFormulaSize
import Lax238815.UniversalRun
import Lax238815.RunsTree
import Lax238815.Pullback
import Lax238815.Tree
import Lax238815Proofs.PolyTimeClosure

set_option linter.unusedVariables.analyzeTactics true

/-!
# Runs of alternating machines in configuration trees

Lemma 5.3: for an alternating machine `M` working in time `2^(n^k)` there are a constant `r`,
unary predicates `σ_aux` and a sentence `φ_{M,u}`, computable from `u` in polynomial time,
such that `M` accepts `u` if and only if some expansion of the `N`-configuration tree `𝔄`
satisfies `φ_tree ∧ φ_{M,u}`, if and only if `φ_tree ∧ φ_{M,u}` has a finite model in which
`↓⁺` is transitive, for `N = n^k + r`.

The paper's proof (the end of Appendix B) takes the constant `r`, the predicates and the
sentence constructed there for the normalised machine. By Lemma B.1 (runs over configuration
trees) and since `𝔄 ⊨ φ_tree`, acceptance gives an expansion of `𝔄`, which is itself a finite
model with `↓⁺` transitive. Conversely, a finite model `𝔅'` with `↓⁺` transitive receives a
tree homomorphism by Lemma B.4, along which the universal sentence `φ_{M,u}` pulls back to an
expansion of `𝔄` by Lemma B.3, and Lemma B.1 gives acceptance.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.TreeHom Lax238815.UniversalSentences
open Lax238815.Machines Lax238815.RunFormula
open Lax238815.SentenceCodes Lax238815.PolynomialTime
open Lax238815.Runs

/-- Not in the paper: the `σ_enc`-names as names of `σ_enc ∪ σ_aux`.
Paper uses: none -/
def Runs.encName {α : Type} : Name Empty → Name α
  | .D i => .D i
  | .C i => .C i
  | .L => .L
  | .desc => .desc
  | .aux p => nomatch p

/-- Not in the paper: the `σ_enc`-reduct of a structure over `σ_enc ∪ σ_aux`, the standard
notion, which the paper uses without defining it: the same domain, and the predicates of
`σ_enc` as in the structure.
Paper uses: none -/
def Runs.reduct {α B : Type} (𝔅' : Struct (Name α) Empty B) : Struct (Name Empty) Empty B where
  rel := fun Q ts => 𝔅'.rel (Runs.encName Q) ts
  const := 𝔅'.const
  ord := 𝔅'.ord

/-- A formula with its predicate names renamed by `f`. -/
def Runs.mapName {ν ν' κ : Type} (f : ν → ν') : Formula ν κ → Formula ν' κ
  | .verum => .verum
  | .atom (.eq s t) => .atom (.eq s t)
  | .atom (.ord o s t) => .atom (.ord o s t)
  | .atom (.rel P ts) => .atom (.rel (f P) ts)
  | .neg φ => .neg (Runs.mapName f φ)
  | .and φ ψ => .and (Runs.mapName f φ) (Runs.mapName f ψ)
  | .or φ ψ => .or (Runs.mapName f φ) (Runs.mapName f ψ)
  | .ex v φ => .ex v (Runs.mapName f φ)
  | .all v φ => .all v (Runs.mapName f φ)
  | .exGe n v φ => .exGe n v (Runs.mapName f φ)

/-- Renaming the predicate names by the identity changes nothing. -/
theorem Runs.mapName_id {ν κ : Type} (φ : Formula ν κ) : Runs.mapName id φ = φ := by
  induction φ with
  | atom a => cases a <;> rfl
  | verum => rfl
  | neg φ ih => simp [Runs.mapName, ih]
  | and φ ψ ih₁ ih₂ => simp [Runs.mapName, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Runs.mapName, ih₁, ih₂]
  | ex v φ ih => simp [Runs.mapName, ih]
  | all v φ ih => simp [Runs.mapName, ih]
  | exGe n v φ ih => simp [Runs.mapName, ih]

/-- Two structures on the same domain that agree on the constants, on the distinguished
symbols and, up to the renaming `f`, on the predicates of a formula at the arities used in
it, give the formula and its renaming the same truth value. -/
theorem Runs.sat_mapName {ν ν' κ A : Type} (f : ν → ν') (𝔄₁ : Struct ν κ A)
    (𝔄₂ : Struct ν' κ A) (hconst : 𝔄₁.const = 𝔄₂.const) (hord : 𝔄₁.ord = 𝔄₂.ord)
    (φ : Formula ν κ)
    (hrel : ∀ Q ts, Atom.rel Q ts ∈ φ.atoms → ∀ as : List A, as.length = ts.length →
      (𝔄₁.rel Q as ↔ 𝔄₂.rel (f Q) as)) (g : Var → A) :
    𝔄₁.Sat g φ ↔ 𝔄₂.Sat g (Runs.mapName f φ) := by
  have hval : ∀ g : Var → A, 𝔄₁.val g = 𝔄₂.val g := by
    intro g
    funext t
    cases t with
    | var v => rfl
    | const c => exact congrFun hconst c
  induction φ generalizing g with
  | verum => exact Iff.rfl
  | atom a =>
    cases a with
    | eq s t =>
      change 𝔄₁.val g s = 𝔄₁.val g t ↔ 𝔄₂.val g s = 𝔄₂.val g t
      rw [hval]
    | ord o s t =>
      change 𝔄₁.ord o (𝔄₁.val g s) (𝔄₁.val g t) ↔ 𝔄₂.ord o (𝔄₂.val g s) (𝔄₂.val g t)
      rw [hval, hord]
    | rel P ts =>
      change 𝔄₁.rel P (ts.map (𝔄₁.val g)) ↔ 𝔄₂.rel (f P) (ts.map (𝔄₂.val g))
      rw [hval]
      exact hrel P ts rfl _ (List.length_map _)
  | neg φ ih => exact not_congr (ih hrel g)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ (fun Q ts h => hrel Q ts (Or.inl h)) g)
      (ih₂ (fun Q ts h => hrel Q ts (Or.inr h)) g)
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ (fun Q ts h => hrel Q ts (Or.inl h)) g)
      (ih₂ (fun Q ts h => hrel Q ts (Or.inr h)) g)
  | ex v φ ih => exact exists_congr fun a => ih hrel _
  | all v φ ih => exact forall_congr' fun a => ih hrel _
  | exGe n v φ ih =>
    exact exists_congr fun s => and_congr Iff.rfl
      (forall_congr' fun a => forall_congr' fun _ => ih hrel _)

/-- Renaming commutes with conjunctions of lists. -/
theorem Runs.mapName_bigAnd {ν ν' κ : Type} (f : ν → ν') (l : List (Formula ν κ)) :
    Runs.mapName f (Formula.bigAnd l) = Formula.bigAnd (l.map (Runs.mapName f)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.bigAnd, Runs.mapName, ih]

/-- Renaming commutes with disjunctions of lists. -/
theorem Runs.mapName_bigOr {ν ν' κ : Type} (f : ν → ν') (l : List (Formula ν κ)) :
    Runs.mapName f (Formula.bigOr l) = Formula.bigOr (l.map (Runs.mapName f)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.bigOr, Runs.mapName, ih]

/-- The sentence `φ_tree` over `σ_enc ∪ σ_aux` is the sentence `φ_tree` over `σ_enc`. -/
theorem Runs.mapName_phiTree {α : Type} (N : ℕ) :
    Runs.mapName (Runs.encName (α := α)) (phiTree N) = phiTree N := by
  simp [phiTree, phiRoot, phiNext, phiChildren, phiChild, valEq, valSame, valSucc, bitLit,
    unary, desc, Formula.imp, Formula.iff, Formula.rel, Runs.mapName, Runs.mapName_bigAnd,
    Runs.mapName_bigOr, Runs.encName, Function.comp_def, apply_ite]

/-- Paper: "Take r, σ_aux, and φ_{M,u} as above."

The sentence cites nothing by number. Reading: "as above" starts from the normalisation of
the machine, "Following Kieroński, we assume without loss of generality that q₀ is the
initial and q_rej the only rejecting state, that every non-halting configuration has exactly
two successor configurations, and that the head never moves left of its initial position;
this affects the running time only by a constant factor."

Paper uses: Lax238815.Normalisation.normalisation -/
theorem Runs.step1 (M : ATM) (k : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
    ∃ (M' : ATM) (ι : M.Letter ↪ M'.Letter)
      (t₁ t₂ : M'.State → M'.Letter → M'.Transition) (rej : M'.State) (c : ℕ),
      M'.Normal t₁ t₂ rej ∧
      M'.WorksInTime (fun n => c * 2 ^ (n ^ k)) ∧
      ∀ u : List M.Letter, M'.Accepts (u.map ι) ↔ M.Accepts u := by
  exact Lax238815.Normalisation.normalisation M k hk hM

/-- Paper: "Take r, σ_aux, and φ_{M,u} as above."

Reading: the constant `r` is the one of "Hence there is a constant r, which does not depend
on u, such that, for N := n^k + r, we have n < 2^N, and every computation path of M on u has
fewer than 2^N steps."

Paper uses: Lax238815.Normalisation.steps_bound -/
theorem Runs.step2 (M : ATM) (k c : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => c * 2 ^ (n ^ k)) :
    ∃ r : ℕ, ∀ u : List M.Letter,
      u.length < 2 ^ (u.length ^ k + r) ∧
      ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf →
        j < 2 ^ (u.length ^ k + r) := by
  exact Lax238815.Normalisation.steps_bound M k c hk hM

/-- Paper: "Take r, σ_aux, and φ_{M,u} as above."

Reading: the sentence `φ_{M,u}` comes with its procedure, "Clearly, φ_{M,u} is computable in
time polynomial in |M| and N. As M is fixed, and k and r do not depend on u, this time is
polynomial in n."
Not in the paper: the part on `φ_tree`, which the same cited statement gives under the same
numbering. The sentences of the paper quoted here do not mention `φ_tree`.

Paper uses: Lax238815.RunFormulaSize.phi_run_polyTime -/
theorem Runs.step3 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (k r : ℕ) :
    ∃ e : Name (Aux M) → ℕ, Function.Injective e ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (phiRun M t₁ t₂ rej u (u.length ^ k + r)))) ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (phiTree (u.length ^ k + r) : Fm (Aux M)))) := by
  exact Lax238815.RunFormulaSize.phi_run_polyTime M t₁ t₂ rej k r

/-- Not in the paper: the code of a conjunction is the token of `∧` followed by the codes of
the two conjuncts, and the letters of an input of `M` are renamed into letters of the
normalised machine letter by letter; both preserve polynomial-time computability.
Paper uses: none -/
theorem Runs.polyTime_conj (M M' : ATM) (ι : M.Letter ↪ M'.Letter)
    (t₁ t₂ : M'.State → M'.Letter → M'.Transition) (rej : M'.State) (k r : ℕ)
    (e : Name (Aux M') → ℕ)
    (htree : PolyTime (fun u : List M'.Letter =>
      code (number e Empty.elim (phiTree (u.length ^ k + r) : Fm (Aux M')))))
    (hrun : PolyTime (fun u : List M'.Letter =>
      code (number e Empty.elim (phiRun M' t₁ t₂ rej u (u.length ^ k + r))))) :
    PolyTime (fun u : List M.Letter =>
      code (number e Empty.elim (Formula.and (phiTree (u.length ^ k + r))
        (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r))))) := by
  have hmap : PolyTime (List.map ι : List M.Letter → List M'.Letter) :=
    Lax238815Proofs.PolyTimeBasics.polyTime_map ι
  have h₁ := Lax238815Proofs.PolyTimeBasics.polyTime_comp hmap htree
  have h₂ := Lax238815Proofs.PolyTimeBasics.polyTime_comp hmap hrun
  refine Lax238815Proofs.PolyTimeBasics.polyTime_of_eq
    (Lax238815Proofs.PolyTimeClosure.polyTime_const_append Token.and.bits
      (Lax238815Proofs.PolyTimeClosure.polyTime_append h₁ h₂)) fun u => ?_
  simp [number, code, tokens, List.flatMap_append]

/-- Not in the paper: `σ_aux` is finite, as a machine has finitely many letters and states.
Paper uses: none -/
theorem Runs.aux_finite (M : ATM) : Finite (Aux M) := by
  have hinj : Function.Injective (fun x : Aux M =>
      match x with
      | .A a => (Sum.inl a : M.Letter ⊕ (M.State ⊕ Unit))
      | .Q q => Sum.inr (Sum.inl q)
      | .H => Sum.inr (Sum.inr ())) := by
    intro x y hxy
    cases x <;> cases y <;> simp_all
  exact Finite.of_injective _ hinj

/-- The predicate name `P` is in `σ_enc ∪ σ_aux` with arity `n`. -/
def Runs.InSig {α : Type} (N : ℕ) (P : Name α) (n : ℕ) : Prop :=
  (P, n) ∈ (sigEnc N ∪ sigAux : Set (Name α × ℕ))

/-- `Good N S φ`: the formula `φ` has no counting quantifiers, its atoms are predicates of
`σ_enc ∪ σ_aux` applied to variables, and its free variables are in `S`. -/
def Runs.Good {α : Type} (N : ℕ) : Set Var → Fm α → Prop
  | _, .verum => True
  | S, .atom (.rel P ts) =>
      Runs.InSig N P ts.length ∧ ∀ t ∈ ts, ∃ v ∈ S, t = Term.var v
  | _, .atom _ => False
  | S, .neg φ => Runs.Good N S φ
  | S, .and φ ψ => Runs.Good N S φ ∧ Runs.Good N S ψ
  | S, .or φ ψ => Runs.Good N S φ ∧ Runs.Good N S ψ
  | S, .ex v φ => Runs.Good N (insert v S) φ
  | S, .all v φ => Runs.Good N (insert v S) φ
  | _, .exGe _ _ _ => False

/-- A good formula has its free variables in `S`, its atoms are predicates of
`σ_enc ∪ σ_aux` at their arities, and it has no counting quantifiers. -/
theorem Runs.good_spec {α : Type} (N : ℕ) (φ : Fm α) (S : Set Var) (h : Runs.Good N S φ) :
    φ.freeVars ⊆ S ∧
      (∀ a ∈ φ.atoms, ∃ P ts, a = Atom.rel P ts ∧ (P, ts.length) ∈ sigEnc N ∪ sigAux) ∧
      φ.CountingFree := by
  induction φ generalizing S with
  | verum => exact ⟨Set.empty_subset _, fun a ha => absurd ha (Set.notMem_empty a), trivial⟩
  | atom a =>
    cases a with
    | eq s t => exact absurd h id
    | ord o s t => exact absurd h id
    | rel P ts =>
      obtain ⟨hsig, hts⟩ := h
      refine ⟨?_, ?_, trivial⟩
      · rintro v ⟨t, ht, hv⟩
        obtain ⟨v', hv', rfl⟩ := hts t ht
        obtain rfl : v = v' := hv
        exact hv'
      · rintro a rfl
        exact ⟨P, ts, rfl, hsig⟩
  | neg φ ih => exact ih S h
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, h₃⟩ := ih₁ S h.1
    obtain ⟨k₁, k₂, k₃⟩ := ih₂ S h.2
    exact ⟨Set.union_subset h₁ k₁, fun a ha => ha.elim (h₂ a) (k₂ a), h₃, k₃⟩
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, h₃⟩ := ih₁ S h.1
    obtain ⟨k₁, k₂, k₃⟩ := ih₂ S h.2
    exact ⟨Set.union_subset h₁ k₁, fun a ha => ha.elim (h₂ a) (k₂ a), h₃, k₃⟩
  | ex v φ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (insert v S) h
    exact ⟨fun w hw => (h₁ hw.1).resolve_left hw.2, h₂, h₃⟩
  | all v φ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (insert v S) h
    exact ⟨fun w hw => (h₁ hw.1).resolve_left hw.2, h₂, h₃⟩
  | exGe n v φ _ => exact absurd h id

/-- A conjunction of a list is good if and only if its members are. -/
theorem Runs.good_bigAnd {α : Type} (N : ℕ) (S : Set Var) (l : List (Fm α)) :
    Runs.Good N S (Formula.bigAnd l) ↔ ∀ φ ∈ l, Runs.Good N S φ := by
  induction l with
  | nil => simp [Formula.bigAnd, Runs.Good]
  | cons φ l ih => simp [Formula.bigAnd, Runs.Good, ih]

/-- A disjunction of a list is good if and only if its members are. -/
theorem Runs.good_bigOr {α : Type} (N : ℕ) (S : Set Var) (l : List (Fm α)) :
    Runs.Good N S (Formula.bigOr l) ↔ ∀ φ ∈ l, Runs.Good N S φ := by
  induction l with
  | nil => simp [Formula.bigOr, Runs.Good]
  | cons φ l ih => simp [Formula.bigOr, Runs.Good, ih]

/-- A unary atom on a variable of `S` is good if its predicate is in the signature. -/
theorem Runs.good_unary {α : Type} (N : ℕ) (S : Set Var) (P : Name α) (v : Var) :
    Runs.Good N S (unary P (Term.var v)) ↔ Runs.InSig N P 1 ∧ v ∈ S := by
  simp [unary, Formula.rel, Runs.Good]

/-- The atom `v ↓⁺ w` is good if both variables are in `S`. -/
theorem Runs.good_desc {α : Type} (N : ℕ) (S : Set Var) (v w : Var) :
    Runs.Good N S (desc (Term.var v) (Term.var w) : Fm α) ↔ v ∈ S ∧ w ∈ S := by
  simp [desc, Formula.rel, Runs.Good, Runs.InSig, sigEnc]

/-- An equivalence is good if and only if both sides are. -/
theorem Runs.good_iff {α : Type} (N : ℕ) (S : Set Var) (φ ψ : Fm α) :
    Runs.Good N S (Formula.iff φ ψ) ↔ Runs.Good N S φ ∧ Runs.Good N S ψ := by
  simp only [Formula.iff, Formula.imp, Runs.Good]
  tauto

/-- `Dᵢ` is a unary predicate of `σ_enc` if and only if `i < N`. -/
theorem Runs.sig_D {α : Type} (N i : ℕ) :
    Runs.InSig N (Name.D i : Name α) 1 ↔ i < N := by
  simp [Runs.InSig, sigEnc, sigAux, IsEncUnary]

/-- `Cᵢ` is a unary predicate of `σ_enc` if and only if `i < N`. -/
theorem Runs.sig_C {α : Type} (N i : ℕ) :
    Runs.InSig N (Name.C i : Name α) 1 ↔ i < N := by
  simp [Runs.InSig, sigEnc, sigAux, IsEncUnary]

/-- `L` is a unary predicate of `σ_enc`. -/
theorem Runs.sig_L {α : Type} (N : ℕ) : Runs.InSig N (Name.L : Name α) 1 := by
  simp [Runs.InSig, sigEnc, IsEncUnary]

/-- The predicates of `σ_aux` are unary. -/
theorem Runs.sig_aux {α : Type} (N : ℕ) (p : α) : Runs.InSig N (Name.aux p) 1 := by
  simp [Runs.InSig, sigAux]

/-- A literal of a bit is good if the bit is in the signature and the variable in `S`. -/
theorem Runs.good_bitLit {α : Type} (N : ℕ) (S : Set Var) (B : ℕ → Name α) (i : ℕ) (b : Bool)
    (v : Var) : Runs.Good N S (bitLit B i b (Term.var v)) ↔
      Runs.InSig N (B i) 1 ∧ v ∈ S := by
  cases b <;> simp [bitLit, Runs.Good, Runs.good_unary]

/-- The comparison `B(v) = ℓ` is good. -/
theorem Runs.good_valEq {α : Type} (N : ℕ) (S : Set Var) (B : ℕ → Name α)
    (hB : B = Name.D ∨ B = Name.C) (ℓ : ℕ) (v : Var) (hv : v ∈ S) :
    Runs.Good N S (valEq N B ℓ (Term.var v)) := by
  rcases hB with rfl | rfl <;>
    simp [valEq, Runs.good_bigAnd, Runs.good_bitLit, Runs.sig_D, Runs.sig_C, hv]

/-- The comparison `B(v) ≥ ℓ` is good. -/
theorem Runs.good_valGe {α : Type} (N : ℕ) (S : Set Var) (B : ℕ → Name α)
    (hB : B = Name.D ∨ B = Name.C) (ℓ : ℕ) (v : Var) (hv : v ∈ S) :
    Runs.Good N S (valGe N B ℓ (Term.var v)) := by
  rcases hB with rfl | rfl <;>
    simp +contextual [valGe, valEq, Runs.Good, Runs.good_bigAnd, Runs.good_bigOr,
      Runs.good_bitLit, Runs.sig_D, Runs.sig_C, hv]
  all_goals
    intro φ x hx _ hφ
    subst hφ
    simp +contextual [Runs.Good, Runs.good_bigAnd, Runs.good_bitLit, Runs.good_unary,
      Runs.sig_D, Runs.sig_C, hv, hx]
    exact fun a ha => ha.trans hx

/-- The comparison `B(v) = B(w)` is good. -/
theorem Runs.good_valSame {α : Type} (N : ℕ) (S : Set Var) (B : ℕ → Name α)
    (hB : B = Name.D ∨ B = Name.C) (v w : Var) (hv : v ∈ S) (hw : w ∈ S) :
    Runs.Good N S (valSame N B (Term.var v) (Term.var w)) := by
  rcases hB with rfl | rfl <;>
    simp +contextual [valSame, Runs.good_bigAnd, Runs.good_iff, Runs.good_unary, Runs.sig_D,
      Runs.sig_C, hv, hw]

/-- The comparison `B(w) = B(v) + 1` is good. -/
theorem Runs.good_valSucc {α : Type} (N : ℕ) (S : Set Var) (B : ℕ → Name α)
    (hB : B = Name.D ∨ B = Name.C) (v w : Var) (hv : v ∈ S) (hw : w ∈ S) :
    Runs.Good N S (valSucc N B (Term.var v) (Term.var w)) := by
  rcases hB with rfl | rfl <;>
    simp +contextual [valSucc, Runs.Good, Runs.good_bigAnd, Runs.good_bigOr, Runs.good_iff,
      Runs.good_unary, Runs.sig_D, Runs.sig_C, hv, hw]
  all_goals
    intro a ha
    refine ⟨?_, fun b hb => hb.trans ha⟩
    intro φ x hx _ hφ
    subst hφ
    simp [Runs.Good, Runs.good_unary, Runs.sig_D, Runs.sig_C, hv, hw, hx]

/-- A conjunction over a list of indices is good if all its members are. -/
theorem Runs.good_bigAnd_map {α ι : Type} (N : ℕ) (S : Set Var) (l : List ι) (f : ι → Fm α)
    (h : ∀ i ∈ l, Runs.Good N S (f i)) : Runs.Good N S (Formula.bigAnd (l.map f)) :=
  (Runs.good_bigAnd N S _).mpr (List.forall_mem_map.mpr h)

/-- A disjunction over a list of indices is good if all its members are. -/
theorem Runs.good_bigOr_map {α ι : Type} (N : ℕ) (S : Set Var) (l : List ι) (f : ι → Fm α)
    (h : ∀ i ∈ l, Runs.Good N S (f i)) : Runs.Good N S (Formula.bigOr (l.map f)) :=
  (Runs.good_bigOr N S _).mpr (List.forall_mem_map.mpr h)

/-- The atom `A_a(v)` is good. -/
theorem Runs.good_letter {M : ATM} (N : ℕ) (S : Set Var) (a : M.Letter) (v : Var) (hv : v ∈ S) :
    Runs.Good N S (letter a (Term.var v)) :=
  (Runs.good_unary N S _ v).mpr ⟨Runs.sig_aux N _, hv⟩

/-- The atom `Q_q(v)` is good. -/
theorem Runs.good_state {M : ATM} (N : ℕ) (S : Set Var) (q : M.State) (v : Var) (hv : v ∈ S) :
    Runs.Good N S (state q (Term.var v)) :=
  (Runs.good_unary N S _ v).mpr ⟨Runs.sig_aux N _, hv⟩

/-- The atom `H(v)` is good. -/
theorem Runs.good_head {M : ATM} (N : ℕ) (S : Set Var) (v : Var) (hv : v ∈ S) :
    Runs.Good N S (head (Term.var v) : Fm (Aux M)) :=
  (Runs.good_unary N S _ v).mpr ⟨Runs.sig_aux N _, hv⟩

/-- The atom `L(v)` is good. -/
theorem Runs.good_L {α : Type} (N : ℕ) (S : Set Var) (v : Var) (hv : v ∈ S) :
    Runs.Good N S (unary .L (Term.var v) : Fm α) :=
  (Runs.good_unary N S _ v).mpr ⟨Runs.sig_L N, hv⟩

/-- The macro `Next(v, w)` is good. -/
theorem Runs.good_next {α : Type} (N : ℕ) (S : Set Var) (v w : Var) (hv : v ∈ S)
    (hw : w ∈ S) : Runs.Good N S (next N (Term.var v) (Term.var w) : Fm α) :=
  ⟨⟨(Runs.good_desc N S v w).mpr ⟨hv, hw⟩, Runs.good_valSame N S _ (Or.inl rfl) v w hv hw⟩,
    Runs.good_valSucc N S _ (Or.inr rfl) v w hv hw⟩

/-- The macro `Down(v, w)` is good. -/
theorem Runs.good_down {α : Type} (N : ℕ) (S : Set Var) (v w : Var) (hv : v ∈ S)
    (hw : w ∈ S) : Runs.Good N S (down N (Term.var v) (Term.var w) : Fm α) :=
  ⟨⟨(Runs.good_desc N S v w).mpr ⟨hv, hw⟩, Runs.good_valSucc N S _ (Or.inl rfl) v w hv hw⟩,
    Runs.good_valSame N S _ (Or.inr rfl) w v hw hv⟩

/-- `Φ₁` is good and has no free variables. -/
theorem Runs.good_phi1 {M : ATM} (N : ℕ) : Runs.Good N ∅ (phi1 M) := by
  refine Runs.good_bigOr_map N _ _ _ fun a _ => ⟨Runs.good_letter N _ a .x (by simp), ?_⟩
  exact Runs.good_bigAnd_map N _ _ _ fun a' _ => Runs.good_letter N _ a' .x (by simp)

/-- `Φ₂` is good and has no free variables. -/
theorem Runs.good_phi2 {M : ATM} (N : ℕ) : Runs.Good N ∅ (phi2 M N) :=
  ⟨⟨(Runs.good_desc N _ .x .y).mpr ⟨by simp, by simp⟩,
    Runs.good_valSame N _ _ (Or.inl rfl) .x .y (by simp) (by simp)⟩,
    Runs.good_head N _ .x (by simp), Runs.good_head N _ .y (by simp)⟩

/-- `Φ₃` is good and has no free variables. -/
theorem Runs.good_phi3 {M : ATM} (N : ℕ) : Runs.Good N ∅ (phi3 M) := by
  refine ⟨(Runs.good_iff N _ _ _).mpr ⟨Runs.good_head N _ .x (by simp), ?_⟩, ?_⟩
  · exact Runs.good_bigOr_map N _ _ _ fun q _ => Runs.good_state N _ q .x (by simp)
  · refine (Runs.good_bigAnd N _ _).mpr fun φ hφ => ?_
    obtain ⟨q, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨q', _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨Runs.good_state N _ q .x (by simp), Runs.good_state N _ q' .x (by simp)⟩

/-- `Φ₄` is good and has no free variables. -/
theorem Runs.good_phi4 {M : ATM} (N : ℕ) : Runs.Good N ∅ (phi4 M N) :=
  ⟨⟨Runs.good_valEq N _ _ (Or.inl rfl) 0 .x (by simp),
    Runs.good_valEq N _ _ (Or.inr rfl) 0 .x (by simp)⟩,
    Runs.good_head N _ .x (by simp), Runs.good_state N _ _ .x (by simp)⟩

/-- `Φ₅` is good and has no free variables. -/
theorem Runs.good_phi5 {M : ATM} (u : List M.Letter) (N : ℕ) : Runs.Good N ∅ (phi5 M u N) := by
  refine (Runs.good_bigAnd N _ _).mpr fun φ hφ => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hφ
  exact ⟨⟨Runs.good_valEq N _ _ (Or.inl rfl) 0 .x (by simp),
    Runs.good_valEq N _ _ (Or.inr rfl) _ .x (by simp)⟩, Runs.good_letter N _ _ .x (by simp)⟩

/-- `Φ₆` is good and has no free variables. -/
theorem Runs.good_phi6 {M : ATM} (u : List M.Letter) (N : ℕ) : Runs.Good N ∅ (phi6 M u N) :=
  ⟨⟨Runs.good_valEq N _ _ (Or.inl rfl) 0 .x (by simp),
    Runs.good_valGe N _ _ (Or.inr rfl) _ .x (by simp)⟩, Runs.good_letter N _ _ .x (by simp)⟩

/-- `Φ₇` is good and has no free variables. -/
theorem Runs.good_phi7 {M : ATM} (N : ℕ) : Runs.Good N ∅ (phi7 M N) := by
  refine ⟨⟨Runs.good_down N _ .x .y (by simp) (by simp), Runs.good_head N _ .x (by simp)⟩, ?_⟩
  exact Runs.good_bigAnd_map N _ _ _ fun a _ => (Runs.good_iff N _ _ _).mpr
    ⟨Runs.good_letter N _ a .x (by simp), Runs.good_letter N _ a .y (by simp)⟩

/-- `Φ₈` is good and has no free variables. -/
theorem Runs.good_phi8 {M : ATM} (N : ℕ) (rej : M.State) : Runs.Good N ∅ (phi8 M rej) :=
  Runs.good_state N _ rej .x (by simp)

/-- `ψ_t(y)` is good, with the free variable `y`. -/
theorem Runs.good_psi {M : ATM} (N : ℕ) (S : Set Var) (hy : Var.y ∈ S) (t : M.Transition) :
    Runs.Good N S (psi N t) := by
  obtain ⟨q', a', d⟩ := t
  cases d with
  | right =>
    exact ⟨⟨Runs.good_letter N _ a' .y hy, Runs.good_valEq N _ _ (Or.inr rfl) _ .y hy⟩,
      Runs.good_next N _ .y .x (by simp [hy]) (by simp),
      Runs.good_head N _ .x (by simp), Runs.good_state N _ q' .x (by simp)⟩
  | left =>
    exact ⟨⟨Runs.good_letter N _ a' .y hy, Runs.good_valEq N _ _ (Or.inr rfl) _ .y hy⟩,
      Runs.good_next N _ .x .y (by simp) (by simp [hy]),
      Runs.good_head N _ .x (by simp), Runs.good_state N _ q' .x (by simp)⟩

/-- `A_a(x) ∧ Q_q(x) ∧ H(x) ∧ Down(x, y)` is good. -/
theorem Runs.good_scans {M : ATM} (N : ℕ) (S : Set Var) (hx : Var.x ∈ S) (hy : Var.y ∈ S)
    (q : M.State) (a : M.Letter) : Runs.Good N S (scans N q a) :=
  ⟨⟨⟨Runs.good_letter N _ a .x hx, Runs.good_state N _ q .x hx⟩, Runs.good_head N _ .x hx⟩,
    Runs.good_down N _ .x .y hx hy⟩

/-- `Φ^∃_{q,a}` is good and has no free variables. -/
theorem Runs.good_phiEx {M : ATM} (N : ℕ) (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    Runs.Good N ∅ (phiEx N q a t₁ t₂) :=
  ⟨⟨Runs.good_scans N _ (by simp) (by simp) q a, Runs.good_L N _ .y (by simp)⟩,
    Runs.good_psi N _ (by simp) t₁, Runs.good_psi N _ (by simp) t₂⟩

/-- `Φ^∀_{q,a}` is good and has no free variables. -/
theorem Runs.good_phiAll {M : ATM} (N : ℕ) (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    Runs.Good N ∅ (phiAll N q a t₁ t₂) :=
  ⟨Runs.good_scans N _ (by simp) (by simp) q a,
    ⟨Runs.good_L N _ .y (by simp), Runs.good_psi N _ (by simp) t₁⟩,
    Runs.good_L N _ .y (by simp), Runs.good_psi N _ (by simp) t₂⟩

/-- `φ_{M,u}` is good and has no free variables. -/
theorem Runs.good_phiRun {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (u : List M.Letter) (N : ℕ) : Runs.Good N ∅ (phiRun M t₁ t₂ rej u N) := by
  refine ⟨⟨(Runs.good_bigAnd N _ _).mpr ?_, (Runs.good_bigAnd N _ _).mpr ?_⟩,
    (Runs.good_bigAnd N _ _).mpr ?_⟩
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Runs.good_phi1 N
    · exact Runs.good_phi2 N
    · exact Runs.good_phi3 N
    · exact Runs.good_phi4 N
    · exact Runs.good_phi5 u N
    · exact Runs.good_phi6 u N
    · exact Runs.good_phi7 N
    · exact Runs.good_phi8 N rej
  · intro φ hφ
    obtain ⟨q, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ
    exact Runs.good_phiEx N q a _ _
  · intro φ hφ
    obtain ⟨q, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ
    exact Runs.good_phiAll N q a _ _

/-- Not in the paper: by construction, `φ_{M,u}` is an `FO²`-sentence over `σ_enc ∪ σ_aux`.
The lemma states this, and the paper's proof leaves it to the construction: every variable
is bound, by the leading quantifiers of a conjunct or by the inner `∀x` of `ψ_t`, there are
neither distinguished symbols nor counting quantifiers, and the predicates are `Dᵢ`, `Cᵢ`
with `i < N`, `L` and those of `σ_aux`, all unary, and the binary `↓⁺`.
Paper uses: none -/
theorem Runs.phiRun_signature (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (u : List M.Letter) (N : ℕ) :
    phiRun M t₁ t₂ rej u N ∈ (FO2 ∅ : Set (Fm (Aux M))) ∧
      (phiRun M t₁ t₂ rej u N).preds ⊆ sigEnc N ∪ sigAux := by
  obtain ⟨hfree, hatoms, hcount⟩ :=
    Runs.good_spec N (phiRun M t₁ t₂ rej u N) ∅ (Runs.good_phiRun t₁ t₂ rej u N)
  refine ⟨⟨⟨Set.subset_empty_iff.mp hfree, ?_⟩, hcount⟩, ?_⟩
  · rintro o ⟨s, t, hst⟩
    obtain ⟨P, ts, hP, _⟩ := hatoms _ hst
    exact absurd hP (by simp)
  · rintro ⟨P, n⟩ ⟨ts, hts, rfl⟩
    obtain ⟨P', ts', hP, hsig⟩ := hatoms _ hts
    obtain ⟨rfl, rfl⟩ := Atom.rel.inj hP
    exact hsig

/-- Paper: "By Lemmas B.1 and B.4, (i) implies (ii),"

The clause for Lemma B.1: an accepted input has an expansion of `𝔄` satisfying `φ_{M,u}`.

Paper uses: Lax238815.RunsTree.runs_tree -/
theorem Runs.step4 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (hacc : M.Accepts u) :
    ∃ P : Aux M → Cell N → Prop,
      (expandBy (configTree N) P).Models (phiRun M t₁ t₂ rej u N) := by
  exact (Lax238815.RunsTree.runs_tree M t₁ t₂ rej hM u N hu hN).mp hacc

/-- Paper: "By Lemmas B.1 and B.4, (i) implies (ii),"

The clause for Lemma B.4: `𝔄 ⊨ φ_tree`, and `φ_tree` is over `σ_enc`, so it holds in every
expansion of `𝔄`.

Paper uses: Lax238815.Tree.tree_models -/
theorem Runs.step5 {α : Type} (N : ℕ) (P : α → Cell N → Prop) :
    (expandBy (configTree N) P).Models (phiTree N) := by
  intro g
  have hsat := (Runs.sat_mapName (Runs.encName (α := α)) (configTree N)
    (expandBy (configTree N) P) rfl rfl (phiTree N)
    (fun Q ts _ as _ => by cases Q <;> first | exact Iff.rfl | exact Empty.elim ‹_›) g).mp
    (Lax238815.Tree.tree_models N g)
  rwa [Runs.mapName_phiTree] at hsat

/-- Paper: "which implies (iii) as 𝔄 is finite and ↓⁺^𝔄 is transitive."

The paper states the two properties of `𝔄` without proof. The evident argument: there are
finitely many words `w` with `|w| < 2^N` and `w'` with `|w'| = N`, and both the proper-prefix
order and the lexicographic order are transitive. That `𝔄` is non-empty is the paper's
convention for structures.

Paper uses: none -/
theorem Runs.step6 (N : ℕ) :
    Finite (Cell N) ∧ Nonempty (Cell N) ∧
      ∀ a b c : Cell N, (configTree N).rel .desc [a, b] → (configTree N).rel .desc [b, c] →
        (configTree N).rel .desc [a, c] := by
  refine ⟨?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun c : Cell N => (c.w, c.w')) := by
      rintro ⟨w, w', _, _⟩ ⟨v, v', _, _⟩ h
      simp_all
    have hfin : (Set.range fun c : Cell N => (c.w, c.w')).Finite :=
      ((List.finite_length_lt Bool (2 ^ N)).prod (List.finite_length_eq Bool N)).subset
        (by rintro _ ⟨c, rfl⟩; exact ⟨c.hw, c.hw'⟩)
    have := hfin.to_subtype
    exact Finite.of_injective_finite_range hinj
  · exact ⟨⟨[], List.replicate N false, by simp, by simp⟩⟩
  · intro a b c hab hbc
    change (a.w <+: b.w ∧ a.w ≠ b.w) ∨ (a.w = b.w ∧ List.Lex (· < ·) a.w' b.w') at hab
    change (b.w <+: c.w ∧ b.w ≠ c.w) ∨ (b.w = c.w ∧ List.Lex (· < ·) b.w' c.w') at hbc
    change (a.w <+: c.w ∧ a.w ≠ c.w) ∨ (a.w = c.w ∧ List.Lex (· < ·) a.w' c.w')
    rcases hab with ⟨p₁, n₁⟩ | ⟨e₁, l₁⟩ <;> rcases hbc with ⟨p₂, n₂⟩ | ⟨e₂, l₂⟩
    · refine Or.inl ⟨p₁.trans p₂, fun hac => n₁ ?_⟩
      exact p₁.eq_of_length_le (by rw [hac]; exact p₂.length_le)
    · exact Or.inl ⟨e₂ ▸ p₁, e₂ ▸ n₁⟩
    · exact Or.inl ⟨e₁ ▸ p₂, e₁ ▸ n₂⟩
    · exact Or.inr ⟨e₁.trans e₂, List.lt_trans l₁ l₂⟩

/-- Paper: "Lemma B.4 yields a tree homomorphism into the σ_enc-reduct of 𝔅',"

Paper uses: Lax238815.Tree.tree_hom -/
theorem Runs.step7 {α B : Type} [Finite B] [Nonempty B] (N : ℕ)
    (𝔅' : Struct (Name α) Empty B) (htree : 𝔅'.Models (phiTree N))
    (htrans : ∀ a b c : B, 𝔅'.rel .desc [a, b] → 𝔅'.rel .desc [b, c] → 𝔅'.rel .desc [a, c]) :
    ∃ h : Cell N → B, IsTreeHom N (Runs.reduct 𝔅') h := by
  have hred : (Runs.reduct 𝔅').Models (phiTree N) := by
    intro g
    have hsat := htree g
    rw [← Runs.mapName_phiTree] at hsat
    exact (Runs.sat_mapName (Runs.encName (α := α)) (Runs.reduct 𝔅') 𝔅' rfl rfl (phiTree N)
      (fun _ _ _ _ _ => Iff.rfl) g).mpr hsat
  exact Lax238815.Tree.tree_hom N (Runs.reduct 𝔅') hred htrans

/-- Paper: "along which φ_{M,u}, which is universal, equality-free, and uses ↓⁺ only
negatively,"

The clause cites nothing by number. Reading: it rests on "By construction, φ_{M,u} is
universal, equality-free, and uses ↓⁺ only negatively, namely in antecedents of implications,
directly or within Next and Down."

Paper uses: Lax238815.UniversalRun.universal_run -/
theorem Runs.step8 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (u : List M.Letter) (N : ℕ) :
    Universal (phiRun M t₁ t₂ rej u N) ∧ EqualityFree (phiRun M t₁ t₂ rej u N) ∧
      OnlyNegatively .desc (phiRun M t₁ t₂ rej u N) := by
  exact Lax238815.UniversalRun.universal_run M t₁ t₂ rej u N

/-- Paper: "pulls back to an expansion of 𝔄 by Lemma B.3;"

The structure `𝔅'` is the expansion of its `σ_enc`-reduct by its own predicates of `σ_aux`,
as far as sentences over `σ_enc ∪ σ_aux` are concerned; the expansion of `𝔄` interprets every
`P` of `σ_aux` as the preimage of `P^𝔅'` under the tree homomorphism.

Paper uses: Lax238815.Pullback.pullback -/
theorem Runs.step9 {α B : Type} [Finite B] [Nonempty B] (N : ℕ)
    (𝔅' : Struct (Name α) Empty B) (h : Cell N → B) (hh : IsTreeHom N (Runs.reduct 𝔅') h)
    (θ : Fm α) (hθ : θ.IsSentence) (hsig : θ.preds ⊆ sigEnc N ∪ sigAux)
    (hord : θ.ordSyms = ∅) (hu : Universal θ) (he : EqualityFree θ)
    (hd : OnlyNegatively .desc θ) (hB : 𝔅'.Models θ) :
    (expandBy (configTree N) fun p c => 𝔅'.rel (.aux p) [h c]).Models θ := by
  have hB' : (expandBy (Runs.reduct 𝔅') fun p b => 𝔅'.rel (.aux p) [b]).Models θ := by
    intro g
    have hsat := (Runs.sat_mapName id 𝔅'
      (expandBy (Runs.reduct 𝔅') fun p b => 𝔅'.rel (.aux p) [b]) rfl rfl θ ?_ g).mp (hB g)
    · rwa [Runs.mapName_id] at hsat
    · intro Q ts hQ as has
      cases Q with
      | aux p =>
        have hmem : (Name.aux p, ts.length) ∈ θ.preds := ⟨ts, hQ, rfl⟩
        rcases hsig hmem with h₁ | ⟨p', hp'⟩
        · simp [sigEnc, IsEncUnary] at h₁
        · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (has.trans (Prod.mk.inj hp').2)
          exact Iff.rfl
      | _ => exact Iff.rfl
  exact Lax238815.Pullback.pullback N (Runs.reduct 𝔅') h hh (fun p b => 𝔅'.rel (.aux p) [b]) θ
    hθ hsig hord hu he hd hB'

/-- Paper: "so M accepts u by Lemma B.1."

Paper uses: Lax238815.RunsTree.runs_tree -/
theorem Runs.step10 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (P : Aux M → Cell N → Prop)
    (hP : (expandBy (configTree N) P).Models (phiRun M t₁ t₂ rej u N)) :
    M.Accepts u := by
  exact (Lax238815.RunsTree.runs_tree M t₁ t₂ rej hM u N hu hN).mpr ⟨P, hP⟩

/--
---
conclusion: Lax238815.Runs.runs
assumptions:
  - Lax238815.Normalisation.normalisation
  - Lax238815.Normalisation.steps_bound
  - Lax238815.RunFormulaSize.phi_run_polyTime
  - Lax238815.RunsTree.runs_tree
  - Lax238815.Tree.tree_models
  - Lax238815.Tree.tree_hom
  - Lax238815.UniversalRun.universal_run
  - Lax238815.Pullback.pullback
---
The constant `r`, the predicates `σ_aux` and the sentence `φ_{M,u}` are those of Appendix B,
for the normalised machine. Acceptance gives an expansion of the configuration tree `𝔄` by
Lemma B.1 and `𝔄 ⊨ φ_tree`, and `𝔄` is finite with `↓⁺` transitive. A finite model with `↓⁺`
transitive receives a tree homomorphism by Lemma B.4, along which `φ_{M,u}` pulls back to an
expansion of `𝔄` by Lemma B.3, so the machine accepts by Lemma B.1.
-/
theorem Runs (M : ATM) (k : ℕ) (hk : 1 ≤ k) (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
    ∃ (r : ℕ) (α : Type) (_ : Finite α) (F : List M.Letter → Fm α) (e : Name α → ℕ),
      Function.Injective e ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (Formula.and (phiTree (u.length ^ k + r)) (F u)))) ∧
      ∀ u : List M.Letter,
        F u ∈ (FO2 ∅ : Set (Fm α)) ∧
        (F u).preds ⊆ sigEnc (u.length ^ k + r) ∪ sigAux ∧
        (M.Accepts u ↔ TreeExpansion (u.length ^ k + r) (F u)) ∧
        (TreeExpansion (u.length ^ k + r) (F u) ↔
          TransitiveModel (u.length ^ k + r) (F u)) := by
  -- paper: "Take r, σ_aux, and φ_{M,u} as above."
  -- the machine `M'` is the normalised machine, whose letters contain those of `M` through `ι`
  obtain ⟨M', ι, t₁, t₂, rej, c, hNormal, hTime, hAcc⟩ := Lax238815Proofs.Runs.step1 M k hk hM
  -- the constant `r`
  obtain ⟨r, hr⟩ := Lax238815Proofs.Runs.step2 M' k c hk hTime
  -- the sentence `φ_{M,u}` with its procedure and the numbering of the predicate names;
  -- the cited statement also gives the procedure for `φ_tree`, under the same numbering
  obtain ⟨e, he, hrun, htree⟩ := Lax238815Proofs.Runs.step3 M' t₁ t₂ rej k r
  -- not in the paper: the statement asks for the code of `φ_tree ∧ φ_{M,u}`, as a function
  -- of an input of `M`
  have hpoly : PolyTime (fun u : List M.Letter =>
      code (number e Empty.elim (Formula.and (phiTree (u.length ^ k + r))
        (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r))))) :=
    Lax238815Proofs.Runs.polyTime_conj M M' ι t₁ t₂ rej k r e htree hrun
  -- not in the paper: `σ_aux` is finite
  have hfinite : Finite (Aux M') := Lax238815Proofs.Runs.aux_finite M'
  refine ⟨r, Aux M', hfinite,
    fun u => phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r), e, he, hpoly, fun u => ?_⟩
  -- the input `u` read over the letters of `M'` has the length of `u`, so `N = n^k + r`
  -- satisfies `n < 2^N`, and every computation path of `M'` has fewer than `2^N` steps
  have hlen : (u.map ι).length = u.length := List.length_map ι
  have hr' := hr (u.map ι)
  rw [hlen] at hr'
  have hu : (u.map ι).length < 2 ^ (u.length ^ k + r) := lt_of_eq_of_lt hlen hr'.1
  have hN : ∀ (j : ℕ) (conf : M'.Config), M'.ReachIn j (M'.initial (u.map ι)) conf →
      j < 2 ^ (u.length ^ k + r) := hr'.2
  -- not in the paper: by construction, `φ_{M,u}` is an `FO²`-sentence over `σ_enc ∪ σ_aux`
  obtain ⟨hFO, hpreds⟩ := Lax238815Proofs.Runs.phiRun_signature M' t₁ t₂ rej (u.map ι)
    (u.length ^ k + r)
  -- paper: "By Lemmas B.1 and B.4, (i) implies (ii),
  have h12 : M.Accepts u →
      TreeExpansion (u.length ^ k + r) (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r)) := by
    intro hacc
    -- the normalised machine accepts the same inputs
    have hacc' : M'.Accepts (u.map ι) := (hAcc u).mpr hacc
    obtain ⟨P, hP⟩ := Lax238815Proofs.Runs.step4 M' t₁ t₂ rej hNormal (u.map ι)
      (u.length ^ k + r) hu hN hacc'
    have hT : (expandBy (configTree (u.length ^ k + r)) P).Models (phiTree (u.length ^ k + r)) :=
      Lax238815Proofs.Runs.step5 (u.length ^ k + r) P
    exact ⟨P, fun g => ⟨hT g, hP g⟩⟩
  -- paper: which implies (iii) as 𝔄 is finite and ↓⁺^𝔄 is transitive."
  have h23 : TreeExpansion (u.length ^ k + r)
      (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r)) →
      TransitiveModel (u.length ^ k + r)
        (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r)) := by
    rintro ⟨P, hP⟩
    obtain ⟨hfin, hne, htrans⟩ := Lax238815Proofs.Runs.step6 (u.length ^ k + r)
    exact ⟨Cell (u.length ^ k + r), hfin, hne, expandBy (configTree (u.length ^ k + r)) P,
      htrans, hP⟩
  have h31 : TransitiveModel (u.length ^ k + r)
      (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r)) → M.Accepts u := by
    -- paper: "Conversely, let 𝔅' be a finite model of φ_tree ∧ φ_{M,u} in which ↓⁺ is
    -- transitive."
    rintro ⟨B, hBfin, hBne, 𝔅', htrans, hB⟩
    -- the two conjuncts hold in `𝔅'`
    have hBtree : 𝔅'.Models (phiTree (u.length ^ k + r)) := fun g => (hB g).1
    have hBrun : 𝔅'.Models (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r)) :=
      fun g => (hB g).2
    -- paper: "Lemma B.4 yields a tree homomorphism into the σ_enc-reduct of 𝔅',
    obtain ⟨h, hh⟩ := Lax238815Proofs.Runs.step7 (u.length ^ k + r) 𝔅' hBtree htrans
    -- paper: along which φ_{M,u}, which is universal, equality-free, and uses ↓⁺ only
    -- negatively,
    obtain ⟨huniv, hfree, hneg⟩ := Lax238815Proofs.Runs.step8 M' t₁ t₂ rej (u.map ι)
      (u.length ^ k + r)
    -- paper: pulls back to an expansion of 𝔄 by Lemma B.3;
    have hA : (expandBy (configTree (u.length ^ k + r))
        fun p c => 𝔅'.rel (.aux p) [h c]).Models
        (phiRun M' t₁ t₂ rej (u.map ι) (u.length ^ k + r)) :=
      Lax238815Proofs.Runs.step9 (u.length ^ k + r) 𝔅' h hh _ hFO.1.1 hpreds
        (Set.subset_empty_iff.mp hFO.1.2) huniv hfree hneg hBrun
    -- paper: so M accepts u by Lemma B.1."
    have hacc' : M'.Accepts (u.map ι) :=
      Lax238815Proofs.Runs.step10 M' t₁ t₂ rej hNormal (u.map ι) (u.length ^ k + r) hu hN
        (fun p c => 𝔅'.rel (.aux p) [h c]) hA
    -- the normalised machine accepts the same inputs
    exact (hAcc u).mp hacc'
  -- the three implications give the two equivalences
  exact ⟨hFO, hpreds, ⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

end Lax238815Proofs
