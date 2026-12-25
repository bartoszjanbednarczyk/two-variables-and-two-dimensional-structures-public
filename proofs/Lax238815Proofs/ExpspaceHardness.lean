import Mathlib.Tactic
import Lax238815.ExpspaceHardness
import Lax238815.AlternatingTime
import Lax238815.Runs
import Lax238815.DescOrders
import Lax238815Proofs.CodeFacts.Readability
import Lax238815Proofs.CodeFacts.Tokenizer
import Lax238815Proofs.PolyTimeBasics
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration.Pieces
import Lax238815Proofs.StepsOnTokens
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Two linear orders are hard for exponential space

Finite satisfiability of `FO²[⪯₁, ⪯₂]` is hard for `ExpSpace`, already for sentences
without constants whose other predicates are unary. The paper's proof: as
`AExpTime = ExpSpace`, it suffices to reduce the acceptance problem of an alternating machine
working in time `2^(n^k)`. In Lean the machine is taken for each language of `ExpSpace`, one
that accepts it, since the cited statement is only the equality `AExpTime = ExpSpace`. An
input `u` is sent to the sentence `ψ_u`, which arises from the sentence `φ_tree ∧ φ_{M,u}` of
the lemma on runs by replacing every atom `s ↓⁺ t` by `s ≺₁ t ∧ t ≺₂ s`. If the machine
accepts `u`, the expansion of the configuration tree given by that lemma, with the two orders
that define `↓⁺`, is a finite ordered model of `ψ_u`; conversely, a finite ordered model of
`ψ_u` in which `↓⁺` is read as `x ≺₁ y ∧ y ≺₂ x`, a transitive relation, is a model as in the
third condition of that lemma.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.SentenceCodes Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax238815.ConfigurationTree Lax238815.TreeFormula Lax238815.Machines
open Lax238815.Runs Lax238815.DescOrders Lax238815.ExpspaceHardness

/-- An atom `s ↓⁺ t` is replaced by the formula `s ≺₁ t ∧ t ≺₂ s`; any other atom is kept. -/
def ExpspaceHardness.replaceAtom {α : Type} : Atom (Name α) Empty → Fm α
  | .eq s t => .atom (.eq s t)
  | .ord o s t => .atom (.ord o s t)
  | .rel .desc [s, t] => descBy s t
  | .rel P ts => .atom (.rel P ts)

/-- The formula with every atom `s ↓⁺ t` replaced by `s ≺₁ t ∧ t ≺₂ s`. -/
def ExpspaceHardness.replaceDesc {α : Type} : Fm α → Fm α
  | .verum => .verum
  | .atom a => ExpspaceHardness.replaceAtom a
  | .neg φ => .neg (ExpspaceHardness.replaceDesc φ)
  | .and φ ψ => .and (ExpspaceHardness.replaceDesc φ) (ExpspaceHardness.replaceDesc ψ)
  | .or φ ψ => .or (ExpspaceHardness.replaceDesc φ) (ExpspaceHardness.replaceDesc ψ)
  | .ex v φ => .ex v (ExpspaceHardness.replaceDesc φ)
  | .all v φ => .all v (ExpspaceHardness.replaceDesc φ)
  | .exGe n v φ => .exGe n v (ExpspaceHardness.replaceDesc φ)

/-- The sentence `ψ_u`, for `θ = φ_{M,u}`: the sentence `φ_tree ∧ θ` with every atom `s ↓⁺ t`
replaced by `s ≺₁ t ∧ t ≺₂ s`, and with its predicate names numbered by `e`. -/
def ExpspaceHardness.psi {α : Type} (e : Name α → ℕ) (N : ℕ) (θ : Fm α) : Formula ℕ ℕ :=
  number e Empty.elim (ExpspaceHardness.replaceDesc (Formula.and (phiTree N) θ))

/-- The configuration tree has a cell: the first cell of the root configuration. -/
theorem ExpspaceHardness.nonempty_cell (N : ℕ) : Nonempty (Cell N) :=
  ⟨⟨[], List.replicate N false, by simp, by simp⟩⟩

/-- The configuration tree has finitely many cells. -/
theorem ExpspaceHardness.finite_cell (N : ℕ) : Finite (Cell N) := by
  have h₁ : Finite {l : List Bool // l.length < 2 ^ N} :=
    (List.finite_length_lt Bool (2 ^ N)).to_subtype
  have h₂ : Finite {l : List Bool // l.length = N} :=
    (List.finite_length_eq Bool N).to_subtype
  exact Finite.of_injective
    (fun c : Cell N => ((⟨c.w, c.hw⟩ : {l : List Bool // l.length < 2 ^ N}),
      (⟨c.w', c.hw'⟩ : {l : List Bool // l.length = N})))
    (by
      rintro ⟨w, w', _, _⟩ ⟨v, v', _, _⟩ h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

/-- An atom whose name is not `↓⁺`, or which has not exactly two terms, is kept. -/
theorem ExpspaceHardness.replaceAtom_rel {α : Type} (P : Name α) (ts : List (Term Empty))
    (h : ¬ (P = Name.desc ∧ ts.length = 2)) :
    ExpspaceHardness.replaceAtom (Atom.rel P ts) = Formula.atom (Atom.rel P ts) := by
  cases P with
  | desc =>
    match ts, h with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], h => exact absurd ⟨rfl, rfl⟩ h
    | _ :: _ :: _ :: _, _ => rfl
  | D i => rfl
  | C i => rfl
  | L => rfl
  | aux p => rfl

/-- A term without constants keeps its value when it is numbered. -/
theorem ExpspaceHardness.val_numberTerm {α B : Type} (𝔅 : Struct ℕ ℕ B)
    (𝔄 : Struct (Name α) Empty B) (g : Var → B) (t : Term Empty) :
    𝔅.val g (numberTerm Empty.elim t) = 𝔄.val g t := by
  cases t with
  | var v => rfl
  | const c => exact c.elim

/-- The meaning of the formula `s ≺₁ t ∧ t ≺₂ s`. -/
theorem ExpspaceHardness.sat_descBy {B : Type} (𝔅 : Struct ℕ ℕ B) (g : Var → B)
    (s t : Term ℕ) :
    𝔅.Sat g (descBy s t) ↔
      strict (𝔅.ord (.le 1)) (𝔅.val g s) (𝔅.val g t) ∧
        strict (𝔅.ord (.le 2)) (𝔅.val g t) (𝔅.val g s) :=
  Iff.rfl

/-- If a structure `𝔄` over the names of the configuration tree and a structure `𝔅` over
numbered names have the same domain, agree on every predicate up to the numbering, except
possibly on `↓⁺` at pairs, agree on the distinguished symbols that occur in the formula, and
`↓⁺` holds of a pair in `𝔄` exactly if `x ≺₁ y ∧ y ≺₂ x` holds of it in `𝔅`, then the
formula holds in `𝔄` exactly if the formula with `↓⁺` replaced, and with its names numbered,
holds in `𝔅`. -/
theorem ExpspaceHardness.sat_replace {α B : Type} (e : Name α → ℕ)
    (𝔄 : Struct (Name α) Empty B) (𝔅 : Struct ℕ ℕ B)
    (hrel : ∀ (P : Name α) (ts : List B), ¬ (P = Name.desc ∧ ts.length = 2) →
      (𝔅.rel (e P) ts ↔ 𝔄.rel P ts))
    (hdesc : ∀ a b : B, 𝔄.rel Name.desc [a, b] ↔
      strict (𝔅.ord (.le 1)) a b ∧ strict (𝔅.ord (.le 2)) b a)
    (φ : Fm α) (hord : ∀ o s t, Atom.ord o s t ∈ φ.atoms → 𝔅.ord o = 𝔄.ord o) (g : Var → B) :
    𝔅.Sat g (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ↔ 𝔄.Sat g φ := by
  induction φ generalizing g with
  | verum => exact Iff.rfl
  | atom a =>
    cases a with
    | eq s t =>
      change 𝔅.val g (numberTerm Empty.elim s) = 𝔅.val g (numberTerm Empty.elim t) ↔
        𝔄.val g s = 𝔄.val g t
      rw [ExpspaceHardness.val_numberTerm 𝔅 𝔄, ExpspaceHardness.val_numberTerm 𝔅 𝔄]
    | ord o s t =>
      change 𝔅.ord o (𝔅.val g (numberTerm Empty.elim s)) (𝔅.val g (numberTerm Empty.elim t)) ↔
        𝔄.ord o (𝔄.val g s) (𝔄.val g t)
      rw [ExpspaceHardness.val_numberTerm 𝔅 𝔄, ExpspaceHardness.val_numberTerm 𝔅 𝔄,
        hord o s t rfl]
    | rel P ts =>
      by_cases h : P = Name.desc ∧ ts.length = 2
      · obtain ⟨rfl, hlen⟩ := h
        obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hlen
        change 𝔅.Sat g (descBy (numberTerm Empty.elim s) (numberTerm Empty.elim t)) ↔
          𝔄.rel Name.desc [𝔄.val g s, 𝔄.val g t]
        rw [hdesc, ExpspaceHardness.sat_descBy, ExpspaceHardness.val_numberTerm 𝔅 𝔄,
          ExpspaceHardness.val_numberTerm 𝔅 𝔄]
      · change 𝔅.Sat g (number e Empty.elim (ExpspaceHardness.replaceAtom (Atom.rel P ts))) ↔
          𝔄.rel P (ts.map (𝔄.val g))
        rw [ExpspaceHardness.replaceAtom_rel P ts h]
        change 𝔅.rel (e P) ((ts.map (numberTerm Empty.elim)).map (𝔅.val g)) ↔
          𝔄.rel P (ts.map (𝔄.val g))
        have hmap : (ts.map (numberTerm Empty.elim)).map (𝔅.val g) = ts.map (𝔄.val g) := by
          rw [List.map_map]
          exact List.map_congr_left fun t _ => ExpspaceHardness.val_numberTerm 𝔅 𝔄 g t
        rw [hmap]
        exact hrel P _ (by simpa using h)
  | neg φ ih => exact not_congr (ih hord g)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ (fun o s t h => hord o s t (Or.inl h)) g)
      (ih₂ (fun o s t h => hord o s t (Or.inr h)) g)
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ (fun o s t h => hord o s t (Or.inl h)) g)
      (ih₂ (fun o s t h => hord o s t (Or.inr h)) g)
  | ex v φ ih => exact exists_congr fun a => ih hord _
  | all v φ ih => exact forall_congr' fun a => ih hord _
  | exGe n v φ ih =>
    exact exists_congr fun s => and_congr Iff.rfl (forall₂_congr fun a _ => ih hord _)

/-- The structure over numbered names with the predicates of `𝔄`, the constants interpreted
by `b₀`, and the two linear orders `le₁` and `le₂`. -/
def ExpspaceHardness.orderedStruct {α B : Type} (e : Name α → ℕ)
    (𝔄 : Struct (Name α) Empty B) (le₁ le₂ : B → B → Prop) (b₀ : B) : Struct ℕ ℕ B where
  rel n ts := ∃ p : Name α, e p = n ∧ 𝔄.rel p ts
  const _ := b₀
  ord
    | .le 1 => le₁
    | .le 2 => le₂
    | _ => fun _ _ => False

/-- The structure over the names of the configuration tree with the predicates of `𝔅`, in
which `↓⁺` holds of a pair exactly if `x ≺₁ y ∧ y ≺₂ x` holds of it in `𝔅`. -/
def ExpspaceHardness.descStruct {α B : Type} (e : Name α → ℕ) (𝔅 : Struct ℕ ℕ B) :
    Struct (Name α) Empty B where
  rel
    | .desc, [a, b] => 𝔅.Sat (asg a b) (descBy Term.x Term.y)
    | p, ts => 𝔅.rel (e p) ts
  const c := c.elim
  ord := 𝔅.ord

/-- Outside `↓⁺` at pairs, the predicates of `descStruct` are those of `𝔅`. -/
theorem ExpspaceHardness.descStruct_rel {α B : Type} (e : Name α → ℕ) (𝔅 : Struct ℕ ℕ B)
    (P : Name α) (ts : List B) (h : ¬ (P = Name.desc ∧ ts.length = 2)) :
    (ExpspaceHardness.descStruct e 𝔅).rel P ts = 𝔅.rel (e P) ts := by
  cases P with
  | desc =>
    match ts, h with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], h => exact absurd ⟨rfl, rfl⟩ h
    | _ :: _ :: _ :: _, _ => rfl
  | D i => rfl
  | C i => rfl
  | L => rfl
  | aux p => rfl

/-- Paper: "As $\mathrm{AExpTime} = \mathrm{ExpSpace}$, some alternating Turing machine
$\mathcal{M}$ with a single tape, working in time $2^{n^k}$, has an $\mathrm{ExpSpace}$-hard
acceptance problem."
Paper uses: Lax238815.AlternatingTime.alternating_time
Not in the paper: the paper takes one machine whose acceptance problem is `ExpSpace`-hard.
The cited statement is only the equality `AExpTime = ExpSpace`, which gives a machine for
each language of `ExpSpace`: the language consists of the words that the machine accepts,
written in two of its letters. One machine for all languages would need, in addition, an
`ExpSpace`-hard language in `ExpSpace`, which no cited statement gives. -/
theorem ExpspaceHardness.step1 (A : Language) (hA : A ∈ EXPSPACE) :
    ∃ (M : ATM) (ι : Bool → M.Letter) (k : ℕ), 1 ≤ k ∧
      M.WorksInTime (fun n => 2 ^ (n ^ k)) ∧ ∀ w : Word, w ∈ A ↔ M.Accepts (w.map ι) := by
  rw [← Lax238815.AlternatingTime.alternating_time] at hA
  obtain ⟨M, ι, k, hk, _, hM, h⟩ := hA
  exact ⟨M, ι, k, hk, hM, h⟩

/-- Paper: "Given an input $u$, let $\psi_u$ arise from
$\varphi_{\mathrm{tree}} \land \varphi_{\mathcal{M},u}$ (Lemma 5.3) by replacing every atom
$t \downarrow^{+} t'$, with $t, t' \in \{x, y\}$, by $t \prec_1 t' \land t' \prec_2 t$."
Paper uses: Lax238815.Runs.runs
This is the lemma on runs for the machine; the sentence `ψ_u` is
`ExpspaceHardness.psi e (u.length ^ k + r) (F u)`. -/
theorem ExpspaceHardness.step2 (M : ATM) (k : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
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
  exact Lax238815.Runs.runs M k hk hM

/-- The atoms admitted in `φ_tree ∧ φ_{M,u}`: equalities, and atoms of the predicates of
`σ_enc ∪ σ_aux`. -/
def ExpspaceHardness.AtomOK {α : Type} (N : ℕ) : Atom (Name α) Empty → Prop
  | .eq _ _ => True
  | .ord _ _ _ => False
  | .rel P ts => (P, ts.length) ∈ (sigEnc N ∪ sigAux : Set (Name α × ℕ))

/-- The formula has its free variables in `V`, no counting quantifiers, and only admitted
atoms. -/
def ExpspaceHardness.Nice {α : Type} (N : ℕ) (V : Set Var) (φ : Fm α) : Prop :=
  φ.freeVars ⊆ V ∧ φ.CountingFree ∧ ∀ a ∈ φ.atoms, ExpspaceHardness.AtomOK N a

/-- `⊤` is such a formula. -/
theorem ExpspaceHardness.Nice.verum {α : Type} (N : ℕ) (V : Set Var) :
    ExpspaceHardness.Nice N V (Formula.verum : Fm α) :=
  ⟨Set.empty_subset V, trivial, fun _ h => h.elim⟩

/-- Such formulas are closed under negation. -/
theorem ExpspaceHardness.Nice.neg {α : Type} {N : ℕ} {V : Set Var} {φ : Fm α}
    (h : ExpspaceHardness.Nice N V φ) : ExpspaceHardness.Nice N V (Formula.neg φ) :=
  h

/-- Such formulas are closed under conjunction. -/
theorem ExpspaceHardness.Nice.and {α : Type} {N : ℕ} {V : Set Var} {φ ψ : Fm α}
    (h₁ : ExpspaceHardness.Nice N V φ) (h₂ : ExpspaceHardness.Nice N V ψ) :
    ExpspaceHardness.Nice N V (Formula.and φ ψ) :=
  ⟨Set.union_subset h₁.1 h₂.1, ⟨h₁.2.1, h₂.2.1⟩,
    fun a ha => ha.elim (h₁.2.2 a) (h₂.2.2 a)⟩

/-- Such formulas are closed under disjunction. -/
theorem ExpspaceHardness.Nice.or {α : Type} {N : ℕ} {V : Set Var} {φ ψ : Fm α}
    (h₁ : ExpspaceHardness.Nice N V φ) (h₂ : ExpspaceHardness.Nice N V ψ) :
    ExpspaceHardness.Nice N V (Formula.or φ ψ) :=
  ⟨Set.union_subset h₁.1 h₂.1, ⟨h₁.2.1, h₂.2.1⟩,
    fun a ha => ha.elim (h₁.2.2 a) (h₂.2.2 a)⟩

/-- Such formulas are closed under implication. -/
theorem ExpspaceHardness.Nice.imp {α : Type} {N : ℕ} {V : Set Var} {φ ψ : Fm α}
    (h₁ : ExpspaceHardness.Nice N V φ) (h₂ : ExpspaceHardness.Nice N V ψ) :
    ExpspaceHardness.Nice N V (Formula.imp φ ψ) :=
  h₁.neg.or h₂

/-- Such formulas are closed under equivalence. -/
theorem ExpspaceHardness.Nice.iff {α : Type} {N : ℕ} {V : Set Var} {φ ψ : Fm α}
    (h₁ : ExpspaceHardness.Nice N V φ) (h₂ : ExpspaceHardness.Nice N V ψ) :
    ExpspaceHardness.Nice N V (Formula.iff φ ψ) :=
  (h₁.imp h₂).and (h₂.imp h₁)

/-- Such formulas are closed under conjunctions of lists. -/
theorem ExpspaceHardness.Nice.bigAnd {α : Type} {N : ℕ} {V : Set Var} {l : List (Fm α)}
    (h : ∀ φ ∈ l, ExpspaceHardness.Nice N V φ) :
    ExpspaceHardness.Nice N V (Formula.bigAnd l) := by
  induction l with
  | nil => exact ExpspaceHardness.Nice.verum N V
  | cons φ l ih =>
    exact (h φ (by simp)).and (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- Such formulas are closed under disjunctions of lists. -/
theorem ExpspaceHardness.Nice.bigOr {α : Type} {N : ℕ} {V : Set Var} {l : List (Fm α)}
    (h : ∀ φ ∈ l, ExpspaceHardness.Nice N V φ) :
    ExpspaceHardness.Nice N V (Formula.bigOr l) := by
  induction l with
  | nil => exact (ExpspaceHardness.Nice.verum N V).neg
  | cons φ l ih =>
    exact (h φ (by simp)).or (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- An existential quantifier binds its variable. -/
theorem ExpspaceHardness.Nice.ex {α : Type} {N : ℕ} {V : Set Var} {v : Var} {φ : Fm α}
    (h : ExpspaceHardness.Nice N (insert v V) φ) :
    ExpspaceHardness.Nice N V (Formula.ex v φ) :=
  ⟨fun _ hw => (h.1 hw.1).resolve_left hw.2, h.2.1, h.2.2⟩

/-- A universal quantifier binds its variable. -/
theorem ExpspaceHardness.Nice.all {α : Type} {N : ℕ} {V : Set Var} {v : Var} {φ : Fm α}
    (h : ExpspaceHardness.Nice N (insert v V) φ) :
    ExpspaceHardness.Nice N V (Formula.all v φ) :=
  ⟨fun _ hw => (h.1 hw.1).resolve_left hw.2, h.2.1, h.2.2⟩

/-- An atom of a unary predicate of `σ_enc` at a variable of `V`. -/
theorem ExpspaceHardness.Nice.unary {α : Type} {N : ℕ} {V : Set Var} {P : Name α} {v : Var}
    (hP : IsEncUnary N P) (hv : v ∈ V) :
    ExpspaceHardness.Nice N V (unary P (Term.var v)) := by
  refine ⟨?_, trivial, ?_⟩
  · rintro w ⟨t, ht, hw⟩
    obtain rfl : t = Term.var v := by simpa [Atom.terms] using ht
    obtain rfl : w = v := hw
    exact hv
  · intro a ha
    rw [show a = Atom.rel P [Term.var v] from ha]
    exact Or.inl (Or.inl ⟨hP, rfl⟩)

/-- An atom `s ↓⁺ t` at variables of `V`. -/
theorem ExpspaceHardness.Nice.desc {α : Type} {N : ℕ} {V : Set Var} {s t : Var}
    (hs : s ∈ V) (ht : t ∈ V) :
    ExpspaceHardness.Nice N V (desc (Term.var s) (Term.var t) : Fm α) := by
  refine ⟨?_, trivial, ?_⟩
  · rintro w ⟨u, hu, hw⟩
    have hu' : u = Term.var s ∨ u = Term.var t := by simpa [Atom.terms] using hu
    rcases hu' with rfl | rfl
    · obtain rfl : w = s := hw
      exact hs
    · obtain rfl : w = t := hw
      exact ht
  · intro a ha
    rw [show a = Atom.rel Name.desc [Term.var s, Term.var t] from ha]
    exact Or.inl (Or.inr rfl)

/-- A literal of a bit of the depth or of the position. -/
theorem ExpspaceHardness.Nice.bitLit {α : Type} {N : ℕ} {V : Set Var} {B : ℕ → Name α}
    {i : ℕ} (b : Bool) {v : Var} (hP : IsEncUnary N (B i)) (hv : v ∈ V) :
    ExpspaceHardness.Nice N V (bitLit B i b (Term.var v)) := by
  cases b
  · exact (ExpspaceHardness.Nice.unary hP hv).neg
  · exact ExpspaceHardness.Nice.unary hP hv

/-- The comparison `B(t) = ℓ`. -/
theorem ExpspaceHardness.Nice.valEq {α : Type} {N : ℕ} {V : Set Var} {B : ℕ → Name α}
    (hB : ∀ i < N, IsEncUnary N (B i)) (ℓ : ℕ) {v : Var} (hv : v ∈ V) :
    ExpspaceHardness.Nice N V (valEq N B ℓ (Term.var v)) :=
  ExpspaceHardness.Nice.bigAnd fun φ hφ => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    exact ExpspaceHardness.Nice.bitLit _ (hB i (List.mem_range.mp hi)) hv

/-- The comparison `B(s) = B(t)`. -/
theorem ExpspaceHardness.Nice.valSame {α : Type} {N : ℕ} {V : Set Var} {B : ℕ → Name α}
    (hB : ∀ i < N, IsEncUnary N (B i)) {s t : Var} (hs : s ∈ V) (ht : t ∈ V) :
    ExpspaceHardness.Nice N V (valSame N B (Term.var s) (Term.var t)) :=
  ExpspaceHardness.Nice.bigAnd fun φ hφ => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    have hi' := hB i (List.mem_range.mp hi)
    exact (ExpspaceHardness.Nice.unary hi' hs).iff (ExpspaceHardness.Nice.unary hi' ht)

/-- The comparison `B(t) = B(s) + 1`. -/
theorem ExpspaceHardness.Nice.valSucc {α : Type} {N : ℕ} {V : Set Var} {B : ℕ → Name α}
    (hB : ∀ i < N, IsEncUnary N (B i)) {s t : Var} (hs : s ∈ V) (ht : t ∈ V) :
    ExpspaceHardness.Nice N V (valSucc N B (Term.var s) (Term.var t)) :=
  ExpspaceHardness.Nice.bigOr fun φ hφ => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    have hi' := List.mem_range.mp hi
    refine (((ExpspaceHardness.Nice.unary (hB i hi') hs).neg.and
      (ExpspaceHardness.Nice.unary (hB i hi') ht)).and
      (ExpspaceHardness.Nice.bigAnd fun ψ hψ => ?_)).and
      (ExpspaceHardness.Nice.bigAnd fun ψ hψ => ?_)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hψ
      have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
      exact (ExpspaceHardness.Nice.unary (hB j hj') hs).and
        (ExpspaceHardness.Nice.unary (hB j hj') ht).neg
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hψ
      have hj' := (List.mem_range.mp hj).trans hi'
      exact (ExpspaceHardness.Nice.unary (hB j hj') hs).iff
        (ExpspaceHardness.Nice.unary (hB j hj') ht)

/-- The sentence `φ_tree` is a sentence without counting quantifiers over `σ_enc`. -/
theorem ExpspaceHardness.nice_phiTree {α : Type} (N : ℕ) :
    ExpspaceHardness.Nice N ∅ (phiTree N : Fm α) := by
  have hD : ∀ i < N, IsEncUnary N (Name.D i : Name α) := fun i hi => hi
  have hC : ∀ i < N, IsEncUnary N (Name.C i : Name α) := fun i hi => hi
  have hL : IsEncUnary N (Name.L : Name α) := trivial
  have hx : Var.x ∈ (insert Var.x ∅ : Set Var) := Or.inl rfl
  have hx' : Var.x ∈ (insert Var.y (insert Var.x ∅) : Set Var) := Or.inr (Or.inl rfl)
  have hy' : Var.y ∈ (insert Var.y (insert Var.x ∅) : Set Var) := Or.inl rfl
  refine ExpspaceHardness.Nice.and (ExpspaceHardness.Nice.and ?_ ?_) ?_
  · exact ExpspaceHardness.Nice.ex
      (((ExpspaceHardness.Nice.valEq hD 0 hx).and (ExpspaceHardness.Nice.valEq hC 0 hx)).and
        (ExpspaceHardness.Nice.unary hL hx).neg)
  · exact ExpspaceHardness.Nice.all ((ExpspaceHardness.Nice.valEq hC _ hx).neg.imp
      (ExpspaceHardness.Nice.ex
        ((((ExpspaceHardness.Nice.desc hx' hy').and
          (ExpspaceHardness.Nice.valSame hD hy' hx')).and
          (ExpspaceHardness.Nice.valSucc hC hx' hy')).and
          ((ExpspaceHardness.Nice.unary hL hx').iff (ExpspaceHardness.Nice.unary hL hy')))))
  · have hchild : ∀ μ : Fm α, ExpspaceHardness.Nice N (insert Var.y (insert Var.x ∅)) μ →
        ExpspaceHardness.Nice N (insert Var.x ∅) (phiChild N μ) := fun μ hμ =>
      ExpspaceHardness.Nice.ex
        ((((ExpspaceHardness.Nice.desc hx' hy').and
          (ExpspaceHardness.Nice.valSucc hD hx' hy')).and
          (ExpspaceHardness.Nice.valEq hC 0 hy')).and hμ)
    exact ExpspaceHardness.Nice.all
      (((ExpspaceHardness.Nice.valEq hC _ hx).and (ExpspaceHardness.Nice.valEq hD _ hx).neg).imp
        ((hchild _ (ExpspaceHardness.Nice.unary hL hy')).and
          (hchild _ (ExpspaceHardness.Nice.unary hL hy').neg)))

/-- An `FO²`-sentence without distinguished symbols over `σ_enc ∪ σ_aux` has only admitted
atoms. -/
theorem ExpspaceHardness.nice_of_mem {α : Type} {N : ℕ} {θ : Fm α}
    (hθ : θ ∈ (FO2 ∅ : Set (Fm α))) (hsig : θ.preds ⊆ sigEnc N ∪ sigAux) :
    ExpspaceHardness.Nice N ∅ θ := by
  obtain ⟨⟨hsent, hordS⟩, hcf⟩ := hθ
  refine ⟨Set.subset_empty_iff.mpr hsent, hcf, fun a ha => ?_⟩
  cases a with
  | eq s t => trivial
  | ord o s t => exact hordS ⟨s, t, ha⟩
  | rel P ts => exact hsig ⟨ts, ha, rfl⟩

/-- A numbered formula over an empty type of constants has no constants. -/
theorem ExpspaceHardness.consts_number {α : Type} (e : Name α → ℕ) (φ : Fm α) :
    (number e Empty.elim φ).consts = ∅ := by
  ext c
  simp only [Formula.consts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, ha, hc⟩
  obtain ⟨b, _, rfl⟩ := (FormulaFacts.mem_atoms_number e Empty.elim φ a).1 ha
  have hterms : (numberAtom e Empty.elim b).terms = b.terms.map (numberTerm Empty.elim) := by
    cases b <;> rfl
  obtain ⟨t, ht, hct⟩ := hc
  rw [hterms] at ht
  obtain ⟨t₀, _, rfl⟩ := List.mem_map.mp ht
  cases t₀ with
  | var v => exact hct
  | const c₀ => exact c₀.elim

/-- The replacement keeps the free variables of an atom. -/
theorem ExpspaceHardness.freeVars_replaceAtom {α : Type} (a : Atom (Name α) Empty) :
    (ExpspaceHardness.replaceAtom a).freeVars = a.vars := by
  cases a with
  | eq s t => rfl
  | ord o s t => rfl
  | rel P ts =>
    by_cases h : P = Name.desc ∧ ts.length = 2
    · obtain ⟨rfl, hlen⟩ := h
      obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hlen
      ext v
      change ((v ∈ (Atom.ord (.le 1) s t : Atom (Name α) Empty).vars ∨
          v ∈ (Atom.ord (.le 1) t s : Atom (Name α) Empty).vars) ∨
        (v ∈ (Atom.ord (.le 2) t s : Atom (Name α) Empty).vars ∨
          v ∈ (Atom.ord (.le 2) s t : Atom (Name α) Empty).vars)) ↔
        v ∈ (Atom.rel Name.desc [s, t] : Atom (Name α) Empty).vars
      simp only [Atom.vars, Atom.terms, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_ofPred_eq, exists_eq_or_imp, exists_eq_left]
      tauto
    · rw [ExpspaceHardness.replaceAtom_rel P ts h]
      rfl

/-- The replacement keeps the free variables of a formula. -/
theorem ExpspaceHardness.freeVars_replaceDesc {α : Type} (φ : Fm α) :
    (ExpspaceHardness.replaceDesc φ).freeVars = φ.freeVars := by
  induction φ with
  | verum => rfl
  | atom a => exact ExpspaceHardness.freeVars_replaceAtom a
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· ∪ ·) ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· ∪ ·) ih₁ ih₂
  | ex v _ ih => exact congrArg (· \ {v}) ih
  | all v _ ih => exact congrArg (· \ {v}) ih
  | exGe _ v _ ih => exact congrArg (· \ {v}) ih

/-- The replacement introduces no counting quantifiers. -/
theorem ExpspaceHardness.countingFree_replaceDesc {α : Type} (φ : Fm α)
    (h : φ.CountingFree) : (ExpspaceHardness.replaceDesc φ).CountingFree := by
  induction φ with
  | verum => trivial
  | atom a =>
    cases a with
    | eq s t => trivial
    | ord o s t => trivial
    | rel P ts =>
      by_cases h : P = Name.desc ∧ ts.length = 2
      · obtain ⟨rfl, hlen⟩ := h
        obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hlen
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      · change (ExpspaceHardness.replaceAtom (Atom.rel P ts)).CountingFree
        rw [ExpspaceHardness.replaceAtom_rel P ts h]
        trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ ih => exact ih h
  | all _ _ ih => exact ih h
  | exGe _ _ _ _ => exact h.elim

/-- An atom of the numbered formula with `↓⁺` replaced is a numbered atom of the formula
other than `s ↓⁺ t`, or an atom of `⪯₁` or of `⪯₂`. -/
theorem ExpspaceHardness.atoms_psi {α : Type} (e : Name α → ℕ) (φ : Fm α) :
    ∀ a ∈ (number e Empty.elim (ExpspaceHardness.replaceDesc φ)).atoms,
      (∃ b ∈ φ.atoms, (∀ s t, b ≠ Atom.rel Name.desc [s, t]) ∧
        a = numberAtom e Empty.elim b) ∨
      (∃ s t, a = Atom.ord (.le 1) s t ∨ a = Atom.ord (.le 2) s t) := by
  induction φ with
  | verum => exact fun _ h => h.elim
  | atom b =>
    intro a ha
    cases b with
    | eq s t => exact Or.inl ⟨_, rfl, (fun _ _ h => by cases h), ha⟩
    | ord o s t => exact Or.inl ⟨_, rfl, (fun _ _ h => by cases h), ha⟩
    | rel P ts =>
      by_cases h : P = Name.desc ∧ ts.length = 2
      · obtain ⟨rfl, hlen⟩ := h
        obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hlen
        rcases ha with (ha | ha) | (ha | ha)
        · exact Or.inr ⟨_, _, Or.inl ha⟩
        · exact Or.inr ⟨_, _, Or.inl ha⟩
        · exact Or.inr ⟨_, _, Or.inr ha⟩
        · exact Or.inr ⟨_, _, Or.inr ha⟩
      · change a ∈ (number e Empty.elim
          (ExpspaceHardness.replaceAtom (Atom.rel P ts))).atoms at ha
        rw [ExpspaceHardness.replaceAtom_rel P ts h] at ha
        exact Or.inl ⟨_, rfl, fun s t hb => h (by cases hb; exact ⟨rfl, rfl⟩), ha⟩
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ =>
    rintro a (ha | ha)
    · rcases ih₁ a ha with ⟨b, hb, h⟩ | h
      · exact Or.inl ⟨b, Or.inl hb, h⟩
      · exact Or.inr h
    · rcases ih₂ a ha with ⟨b, hb, h⟩ | h
      · exact Or.inl ⟨b, Or.inr hb, h⟩
      · exact Or.inr h
  | or _ _ ih₁ ih₂ =>
    rintro a (ha | ha)
    · rcases ih₁ a ha with ⟨b, hb, h⟩ | h
      · exact Or.inl ⟨b, Or.inl hb, h⟩
      · exact Or.inr h
    · rcases ih₂ a ha with ⟨b, hb, h⟩ | h
      · exact Or.inl ⟨b, Or.inr hb, h⟩
      · exact Or.inr h
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih
  | exGe _ _ _ ih => exact ih

/-- Paper: "Then $\psi_u$ is an $\mathrm{FO}^2[\{\preceq_1, \preceq_2\}]$-sentence whose other
symbols are unary,"
Paper uses: none
The paper states this without proof. The evident argument: the replacement leaves only the
orders `⪯₁`, `⪯₂` as distinguished symbols and only unary names, and numbering adds no
constants. -/
theorem ExpspaceHardness.step3 {α : Type} (e : Name α → ℕ) (N : ℕ) (θ : Fm α)
    (hθ : θ ∈ (FO2 ∅ : Set (Fm α))) (hsig : θ.preds ⊆ sigEnc N ∪ sigAux) :
    ExpspaceHardness.psi e N θ ∈ (FO2 {OrdSym.le 1, OrdSym.le 2} : Set (Formula ℕ ℕ)) ∧
      (ExpspaceHardness.psi e N θ).UnaryAuxiliary := by
  have hnice : ExpspaceHardness.Nice N ∅ (Formula.and (phiTree N) θ) :=
    (ExpspaceHardness.nice_phiTree N).and (ExpspaceHardness.nice_of_mem hθ hsig)
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · unfold ExpspaceHardness.psi Formula.IsSentence
    rw [FormulaFacts.freeVars_number, ExpspaceHardness.freeVars_replaceDesc]
    exact Set.subset_empty_iff.mp hnice.1
  · rintro o ⟨s, t, h⟩
    rcases ExpspaceHardness.atoms_psi e _ _ h with ⟨b, hb, _, hab⟩ | ⟨s', t', h' | h'⟩
    · cases b with
      | eq s' t' => cases hab
      | ord o' s' t' => exact (hnice.2.2 _ hb).elim
      | rel P ts => cases hab
    · cases h'
      exact Or.inl rfl
    · cases h'
      exact Or.inr rfl
  · exact (FormulaFacts.countingFree_number _ _ _).2
      (ExpspaceHardness.countingFree_replaceDesc _ hnice.2.1)
  · exact ExpspaceHardness.consts_number e _
  · rintro ⟨n, k⟩ ⟨ts, h, hk⟩
    rcases ExpspaceHardness.atoms_psi e _ _ h with ⟨b, hb, hnd, hab⟩ | ⟨s', t', h' | h'⟩
    · cases b with
      | eq s' t' => cases hab
      | ord o' s' t' => cases hab
      | rel P ts' =>
        injection hab with hn hts
        have hk' : ts.length = k := hk
        have hlen : ts'.length = k := by rw [← hk', hts, List.length_map]
        rcases hnice.2.2 _ hb with (⟨_, h1⟩ | h2) | ⟨p, hp⟩
        · exact hlen ▸ h1
        · obtain ⟨rfl, hl2⟩ := Prod.mk.inj h2
          obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hl2
          exact absurd rfl (hnd s t)
        · exact hlen ▸ (Prod.mk.inj hp).2
    · cases h'
    · cases h'

/-- One step of the buffer of a transducer that rewrites patterns: the letter read is added
to the buffer as long as the buffer can still grow into a pattern, which `v` tells, and
otherwise the buffer is emptied. -/
def ExpspaceHardness.bufStep {Γ : Type} (v : List Γ → Bool) (buf : List Γ) (x : Γ) : List Γ :=
  if v (buf ++ [x]) then buf ++ [x] else []

/-- The word written at one step: nothing while the buffer grows, and otherwise the buffer
with the letter read, rewritten by `R`. -/
def ExpspaceHardness.bufOut {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ)
    (buf : List Γ) (x : Γ) : List Γ :=
  if v (buf ++ [x]) then [] else R (buf ++ [x])

/-- The word written by the transducer started with a buffer on a word; at the end the
buffer is written. -/
def ExpspaceHardness.bufRun {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ) :
    List Γ → List Γ → List Γ :=
  PolyTimeClosure.transduce (ExpspaceHardness.bufStep v) (ExpspaceHardness.bufOut v R) id

/-- A letter that lets the buffer grow is written later. -/
theorem ExpspaceHardness.bufRun_grow {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ)
    (buf : List Γ) (x : Γ) (w : List Γ) (h : v (buf ++ [x]) = true) :
    ExpspaceHardness.bufRun v R buf (x :: w) = ExpspaceHardness.bufRun v R (buf ++ [x]) w := by
  change ExpspaceHardness.bufOut v R buf x ++
    ExpspaceHardness.bufRun v R (ExpspaceHardness.bufStep v buf x) w = _
  simp [ExpspaceHardness.bufOut, ExpspaceHardness.bufStep, h]

/-- A letter that does not let the buffer grow makes the transducer write the buffer and the
letter, rewritten. -/
theorem ExpspaceHardness.bufRun_flush {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ)
    (buf : List Γ) (x : Γ) (w : List Γ) (h : v (buf ++ [x]) = false) :
    ExpspaceHardness.bufRun v R buf (x :: w) =
      R (buf ++ [x]) ++ ExpspaceHardness.bufRun v R [] w := by
  change ExpspaceHardness.bufOut v R buf x ++
    ExpspaceHardness.bufRun v R (ExpspaceHardness.bufStep v buf x) w = _
  simp [ExpspaceHardness.bufOut, ExpspaceHardness.bufStep, h]

/-- Letters with which no pattern begins are copied. -/
theorem ExpspaceHardness.bufRun_pass {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ)
    (pats : List (List Γ)) (hv : ∀ b, v b = true ↔ ∃ p ∈ pats, b <+: p ∧ b ≠ p)
    (hR : ∀ b, b ∉ pats → R b = b) (w rest : List Γ)
    (hw : ∀ x ∈ w, ∀ p ∈ pats, p.head? ≠ some x) :
    ExpspaceHardness.bufRun v R [] (w ++ rest) = w ++ ExpspaceHardness.bufRun v R [] rest := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x (by simp)
    have hv' : v ([] ++ [x]) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨p, hp, ⟨z, rfl⟩, _⟩ := (hv _).mp h
      exact hx _ hp rfl
    have hR' : R ([] ++ [x]) = [x] := hR _ fun hmem => hx _ hmem rfl
    rw [List.cons_append, ExpspaceHardness.bufRun_flush v R [] x _ hv', hR',
      ih fun y hy => hw y (by simp [hy])]
    rfl

/-- A pattern is rewritten, if no pattern is a proper prefix of another. -/
theorem ExpspaceHardness.bufRun_replace {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ)
    (pats : List (List Γ)) (hv : ∀ b, v b = true ↔ ∃ p ∈ pats, b <+: p ∧ b ≠ p)
    (hanti : ∀ p ∈ pats, ∀ q ∈ pats, p <+: q → p = q) (buf w rest : List Γ) (hw : w ≠ [])
    (hp : buf ++ w ∈ pats) :
    ExpspaceHardness.bufRun v R buf (w ++ rest) =
      R (buf ++ w) ++ ExpspaceHardness.bufRun v R [] rest := by
  induction w generalizing buf with
  | nil => exact absurd rfl hw
  | cons x w ih =>
    cases w with
    | nil =>
      have hv' : v (buf ++ [x]) = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨q, hq, hpre, hne⟩ := (hv _).mp h
        exact hne (hanti _ hp q hq hpre)
      exact ExpspaceHardness.bufRun_flush v R buf x rest hv'
    | cons y w =>
      have hv' : v (buf ++ [x]) = true :=
        (hv _).mpr ⟨_, hp, ⟨y :: w, by simp⟩, fun h => by
          have hlen := congrArg List.length h
          simp at hlen⟩
      rw [List.cons_append, ExpspaceHardness.bufRun_grow v R buf x _ hv']
      have h := ih (buf ++ [x]) (by simp) (by simpa using hp)
      simpa using h

/-- A word that is no prefix of a pattern, and has no pattern as a prefix, is copied, if no
pattern begins with one of its letters after the buffer. -/
theorem ExpspaceHardness.bufRun_keep {Γ : Type} (v : List Γ → Bool) (R : List Γ → List Γ)
    (pats : List (List Γ)) (hv : ∀ b, v b = true ↔ ∃ p ∈ pats, b <+: p ∧ b ≠ p)
    (hR : ∀ b, b ∉ pats → R b = b) (buf w rest : List Γ) (hbuf : buf = [] ∨ v buf = true)
    (hw : ∀ x ∈ w, ∀ p ∈ pats, p.head? ≠ some x)
    (hinc : ∀ p ∈ pats, ¬ (buf ++ w) <+: p ∧ ¬ p <+: (buf ++ w)) :
    ExpspaceHardness.bufRun v R buf (w ++ rest) =
      buf ++ w ++ ExpspaceHardness.bufRun v R [] rest := by
  induction w generalizing buf with
  | nil =>
    rcases hbuf with rfl | hb
    · rfl
    · obtain ⟨p, hp, hpre, _⟩ := (hv _).mp hb
      exact absurd (by simpa using hpre) (hinc p hp).1
  | cons x w ih =>
    by_cases hvb : v (buf ++ [x]) = true
    · rw [List.cons_append, ExpspaceHardness.bufRun_grow v R buf x _ hvb,
        ih (buf ++ [x]) (Or.inr hvb) (fun y hy => hw y (by simp [hy])) (by simpa using hinc)]
      simp
    · have hvb' : v (buf ++ [x]) = false := by simpa using hvb
      have hmem : buf ++ [x] ∉ pats := fun hmem => (hinc _ hmem).2 ⟨w, by simp⟩
      rw [List.cons_append, ExpspaceHardness.bufRun_flush v R buf x _ hvb', hR _ hmem,
        ExpspaceHardness.bufRun_pass v R pats hv hR w rest fun y hy => hw y (by simp [hy])]
      simp

/-- The tokens of the atom `s ↓⁺ t`, where `d` is the number of the name `↓⁺`. -/
def ExpspaceHardness.descPattern (d : ℕ) (s t : Var) : List Token :=
  Token.rel :: (numTokens d ++ [varToken s, varToken t, Token.stop])

/-- The four patterns: the tokens of the atoms `s ↓⁺ t` for variables `s` and `t`. -/
def ExpspaceHardness.descPatterns (d : ℕ) : List (List Token) :=
  [ExpspaceHardness.descPattern d .x .x, ExpspaceHardness.descPattern d .x .y,
    ExpspaceHardness.descPattern d .y .x, ExpspaceHardness.descPattern d .y .y]

/-- The patterns are the tokens of the atoms `s ↓⁺ t`. -/
theorem ExpspaceHardness.mem_descPatterns (d : ℕ) (p : List Token) :
    p ∈ ExpspaceHardness.descPatterns d ↔ ∃ s t, p = ExpspaceHardness.descPattern d s t := by
  constructor
  · intro h
    simp only [ExpspaceHardness.descPatterns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  · rintro ⟨s, t, rfl⟩
    cases s <;> cases t <;> simp [ExpspaceHardness.descPatterns]

/-- The two variables have different tokens. -/
theorem ExpspaceHardness.varToken_injective : Function.Injective varToken := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- The token of a variable is not the token of predicates. -/
theorem ExpspaceHardness.varToken_ne_rel (v : Var) : varToken v ≠ Token.rel := by
  cases v <;> simp [varToken]

/-- The token of a variable is not the stop token. -/
theorem ExpspaceHardness.varToken_ne_stop (v : Var) : varToken v ≠ Token.stop := by
  cases v <;> simp [varToken]

/-- The token of predicates is not among the tokens of a number. -/
theorem ExpspaceHardness.numTokens_ne_rel (n : ℕ) : ∀ tk ∈ numTokens n, tk ≠ Token.rel := by
  intro tk hx
  simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨b, _, rfl⟩ | rfl
  · cases b <;> simp
  · simp

/-- A pattern determines its two variables. -/
theorem ExpspaceHardness.descPattern_inj {d : ℕ} {s t s' t' : Var}
    (h : ExpspaceHardness.descPattern d s t = ExpspaceHardness.descPattern d s' t') :
    s = s' ∧ t = t' := by
  simp only [ExpspaceHardness.descPattern, List.cons.injEq, true_and,
    List.append_cancel_left_eq, and_true] at h
  exact ⟨ExpspaceHardness.varToken_injective h.1, ExpspaceHardness.varToken_injective h.2⟩

/-- The four patterns have the same length. -/
theorem ExpspaceHardness.length_descPattern (d : ℕ) (s t : Var) :
    (ExpspaceHardness.descPattern d s t).length = (numTokens d).length + 4 := by
  simp [ExpspaceHardness.descPattern]

/-- No pattern is a proper prefix of another: they have the same length. -/
theorem ExpspaceHardness.descPatterns_anti (d : ℕ) :
    ∀ p ∈ ExpspaceHardness.descPatterns d, ∀ q ∈ ExpspaceHardness.descPatterns d,
      p <+: q → p = q := by
  intro p hp q hq hpre
  obtain ⟨s, t, rfl⟩ := (ExpspaceHardness.mem_descPatterns d p).mp hp
  obtain ⟨s', t', rfl⟩ := (ExpspaceHardness.mem_descPatterns d q).mp hq
  exact hpre.eq_of_length
    (by rw [ExpspaceHardness.length_descPattern, ExpspaceHardness.length_descPattern])

/-- Every pattern begins with the token of predicates. -/
theorem ExpspaceHardness.descPatterns_head (d : ℕ) (tk : Token) (hx : tk ≠ Token.rel) :
    ∀ p ∈ ExpspaceHardness.descPatterns d, p.head? ≠ some tk := by
  intro p hp h
  obtain ⟨s, t, rfl⟩ := (ExpspaceHardness.mem_descPatterns d p).mp hp
  simp only [ExpspaceHardness.descPattern, List.head?_cons, Option.some.injEq] at h
  exact hx h.symm

/-- A test for the proper prefixes of the patterns and a rewriting of the patterns: the
tokens of `s ↓⁺ t` become the tokens of `s ≺₁ t ∧ t ≺₂ s`. -/
theorem ExpspaceHardness.exists_table (d : ℕ) :
    ∃ (v : List Token → Bool) (R : List Token → List Token),
      (∀ b, v b = true ↔ ∃ p ∈ ExpspaceHardness.descPatterns d, b <+: p ∧ b ≠ p) ∧
      (∀ b, b ∉ ExpspaceHardness.descPatterns d → R b = b) ∧
      (∀ s t, R (ExpspaceHardness.descPattern d s t) =
        tokens (descBy (Term.var s) (Term.var t) : Formula ℕ ℕ)) := by
  classical
  refine ⟨fun b => decide (∃ p ∈ ExpspaceHardness.descPatterns d, b <+: p ∧ b ≠ p),
    fun b => if h : ∃ s t, b = ExpspaceHardness.descPattern d s t then
      tokens (descBy (Term.var h.choose) (Term.var h.choose_spec.choose) : Formula ℕ ℕ)
      else b,
    fun b => by simp, fun b hb => ?_, fun s t => ?_⟩
  · exact dif_neg (by rwa [← ExpspaceHardness.mem_descPatterns])
  · have h : ∃ s' t', ExpspaceHardness.descPattern d s t =
        ExpspaceHardness.descPattern d s' t' := ⟨s, t, rfl⟩
    beta_reduce
    rw [dif_pos h]
    obtain ⟨h1, h2⟩ := ExpspaceHardness.descPattern_inj h.choose_spec.choose_spec
    exact congrArg₂ (fun a b => tokens (descBy (Term.var a) (Term.var b) : Formula ℕ ℕ))
      h1.symm h2.symm

/-- The variable that a term without constants is. -/
def ExpspaceHardness.termVar : Term Empty → Var
  | .var v => v
  | .const c => c.elim

/-- A numbered term without constants is a variable. -/
theorem ExpspaceHardness.numberTerm_eq (t : Term Empty) :
    numberTerm Empty.elim t = Term.var (ExpspaceHardness.termVar t) := by
  cases t with
  | var v => rfl
  | const c => exact c.elim

/-- The tokens of a numbered term without constants: the token of its variable. -/
theorem ExpspaceHardness.termTokens_number (t : Term Empty) :
    termTokens (numberTerm Empty.elim t) = [varToken (ExpspaceHardness.termVar t)] := by
  rw [ExpspaceHardness.numberTerm_eq]
  rfl

/-- The tokens of a list of numbered terms without constants. -/
theorem ExpspaceHardness.flatMap_termTokens (ts : List (Term Empty)) :
    (ts.map (numberTerm Empty.elim)).flatMap termTokens =
      ts.map fun t => varToken (ExpspaceHardness.termVar t) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.flatMap_cons, ExpspaceHardness.termTokens_number, ih]
    rfl

/-- The tokens of an atom other than `s ↓⁺ t` are no prefix of a pattern and have no pattern
as a prefix. -/
theorem ExpspaceHardness.rel_not_pattern {α : Type} (e : Name α → ℕ)
    (he : Function.Injective e) (P : Name α) (ts : List (Term Empty))
    (h : ¬ (P = Name.desc ∧ ts.length = 2)) (s t : Var) (z z' : List Token) :
    Token.rel :: (numTokens (e P) ++
        ((ts.map fun t => varToken (ExpspaceHardness.termVar t)) ++ [Token.stop])) ++ z ≠
      ExpspaceHardness.descPattern (e Name.desc) s t ++ z' := by
  intro heq
  simp only [ExpspaceHardness.descPattern, List.cons_append, List.cons.injEq, true_and,
    List.append_assoc] at heq
  obtain ⟨hP, hrest⟩ := CodeFacts.numTokens_append_inj heq
  have hP' : P = Name.desc := he hP
  match ts, h with
  | [], _ =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq] at hrest
    exact ExpspaceHardness.varToken_ne_stop s hrest.1.symm
  | [a], _ =>
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at hrest
    exact ExpspaceHardness.varToken_ne_stop t hrest.2.1.symm
  | [a, b], h => exact h ⟨hP', rfl⟩
  | a :: b :: c :: l, _ =>
    simp only [List.map_cons, List.nil_append, List.cons_append, List.cons.injEq] at hrest
    exact ExpspaceHardness.varToken_ne_stop _ hrest.2.2.1

/-- On the tokens of a numbered formula the transducer writes the tokens of the formula with
`↓⁺` replaced. -/
theorem ExpspaceHardness.bufRun_tokens {α : Type} (e : Name α → ℕ) (he : Function.Injective e)
    (v : List Token → Bool) (R : List Token → List Token)
    (hv : ∀ b, v b = true ↔
      ∃ p ∈ ExpspaceHardness.descPatterns (e Name.desc), b <+: p ∧ b ≠ p)
    (hR : ∀ b, b ∉ ExpspaceHardness.descPatterns (e Name.desc) → R b = b)
    (hRp : ∀ s t, R (ExpspaceHardness.descPattern (e Name.desc) s t) =
      tokens (descBy (Term.var s) (Term.var t) : Formula ℕ ℕ))
    (φ : Fm α) (rest : List Token) :
    ExpspaceHardness.bufRun v R [] (tokens (number e Empty.elim φ) ++ rest) =
      tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ++
        ExpspaceHardness.bufRun v R [] rest := by
  have pass : ∀ (w rest : List Token), (∀ tk ∈ w, tk ≠ Token.rel) →
      ExpspaceHardness.bufRun v R [] (w ++ rest) =
        w ++ ExpspaceHardness.bufRun v R [] rest :=
    fun w rest hw => ExpspaceHardness.bufRun_pass v R _ hv hR w rest fun tk hx =>
      ExpspaceHardness.descPatterns_head _ tk (hw tk hx)
  have pass1 : ∀ (tk : Token) (rest : List Token), tk ≠ Token.rel →
      ExpspaceHardness.bufRun v R [] (tk :: rest) =
        tk :: ExpspaceHardness.bufRun v R [] rest :=
    fun tk rest hx => pass [tk] rest (by simpa using hx)
  induction φ generalizing rest with
  | verum => exact pass1 _ _ (by simp)
  | neg φ ih =>
    change ExpspaceHardness.bufRun v R [] (Token.neg :: (tokens (number e Empty.elim φ) ++ rest))
      = Token.neg :: (tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ++
        ExpspaceHardness.bufRun v R [] rest)
    rw [pass1 _ _ (by simp), ih]
  | and φ ψ ih₁ ih₂ =>
    change ExpspaceHardness.bufRun v R [] (Token.and ::
        ((tokens (number e Empty.elim φ) ++ tokens (number e Empty.elim ψ)) ++ rest))
      = Token.and :: ((tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ++
        tokens (number e Empty.elim (ExpspaceHardness.replaceDesc ψ))) ++
        ExpspaceHardness.bufRun v R [] rest)
    rw [pass1 _ _ (by simp), List.append_assoc, ih₁, ih₂, List.append_assoc]
  | or φ ψ ih₁ ih₂ =>
    change ExpspaceHardness.bufRun v R [] (Token.or ::
        ((tokens (number e Empty.elim φ) ++ tokens (number e Empty.elim ψ)) ++ rest))
      = Token.or :: ((tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ++
        tokens (number e Empty.elim (ExpspaceHardness.replaceDesc ψ))) ++
        ExpspaceHardness.bufRun v R [] rest)
    rw [pass1 _ _ (by simp), List.append_assoc, ih₁, ih₂, List.append_assoc]
  | ex w φ ih =>
    change ExpspaceHardness.bufRun v R [] (Token.ex :: varToken w ::
        (tokens (number e Empty.elim φ) ++ rest))
      = Token.ex :: varToken w ::
        (tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ++
          ExpspaceHardness.bufRun v R [] rest)
    rw [pass1 _ _ (by simp), pass1 _ _ (ExpspaceHardness.varToken_ne_rel w), ih]
  | all w φ ih =>
    change ExpspaceHardness.bufRun v R [] (Token.all :: varToken w ::
        (tokens (number e Empty.elim φ) ++ rest))
      = Token.all :: varToken w ::
        (tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) ++
          ExpspaceHardness.bufRun v R [] rest)
    rw [pass1 _ _ (by simp), pass1 _ _ (ExpspaceHardness.varToken_ne_rel w), ih]
  | exGe n w φ ih =>
    change ExpspaceHardness.bufRun v R [] (Token.exGe ::
        ((numTokens n ++ varToken w :: tokens (number e Empty.elim φ)) ++ rest))
      = Token.exGe :: ((numTokens n ++ varToken w ::
        tokens (number e Empty.elim (ExpspaceHardness.replaceDesc φ))) ++
          ExpspaceHardness.bufRun v R [] rest)
    rw [pass1 _ _ (by simp), List.append_assoc, pass _ _ (ExpspaceHardness.numTokens_ne_rel n),
      List.cons_append, pass1 _ _ (ExpspaceHardness.varToken_ne_rel w), ih, List.append_assoc,
      List.cons_append]
  | atom a =>
    cases a with
    | eq s t =>
      refine pass _ rest ?_
      change ∀ tk ∈ Token.eq :: (termTokens (numberTerm Empty.elim s) ++
        termTokens (numberTerm Empty.elim t)), tk ≠ Token.rel
      rw [ExpspaceHardness.termTokens_number, ExpspaceHardness.termTokens_number]
      intro tk hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · exact ExpspaceHardness.varToken_ne_rel _
      · exact ExpspaceHardness.varToken_ne_rel _
    | ord o s t =>
      refine pass _ rest ?_
      change ∀ tk ∈ ordTokens o ++ (termTokens (numberTerm Empty.elim s) ++
        termTokens (numberTerm Empty.elim t)), tk ≠ Token.rel
      rw [ExpspaceHardness.termTokens_number, ExpspaceHardness.termTokens_number]
      intro tk hx
      simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · cases o with
        | le i =>
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact ExpspaceHardness.numTokens_ne_rel i tk hx
        | succ i =>
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact ExpspaceHardness.numTokens_ne_rel i tk hx
      · exact ExpspaceHardness.varToken_ne_rel _
      · exact ExpspaceHardness.varToken_ne_rel _
    | rel P ts =>
      have htok : tokens (number e Empty.elim (Formula.atom (Atom.rel P ts))) =
          Token.rel :: (numTokens (e P) ++
            ((ts.map fun t => varToken (ExpspaceHardness.termVar t)) ++ [Token.stop])) := by
        change Token.rel :: (numTokens (e P) ++
          ((ts.map (numberTerm Empty.elim)).flatMap termTokens ++ [Token.stop])) = _
        rw [ExpspaceHardness.flatMap_termTokens]
      by_cases h : P = Name.desc ∧ ts.length = 2
      · obtain ⟨rfl, hlen⟩ := h
        obtain ⟨s, t, rfl⟩ := List.length_eq_two.mp hlen
        have hpat : tokens (number e Empty.elim (Formula.atom (Atom.rel Name.desc [s, t]))) =
            ExpspaceHardness.descPattern (e Name.desc) (ExpspaceHardness.termVar s)
              (ExpspaceHardness.termVar t) := by
          rw [htok]
          rfl
        have hout : tokens (number e Empty.elim (ExpspaceHardness.replaceDesc
            (Formula.atom (Atom.rel Name.desc [s, t])))) =
            tokens (descBy (Term.var (ExpspaceHardness.termVar s))
              (Term.var (ExpspaceHardness.termVar t)) : Formula ℕ ℕ) := by
          change tokens (descBy (numberTerm Empty.elim s) (numberTerm Empty.elim t) :
            Formula ℕ ℕ) = _
          rw [ExpspaceHardness.numberTerm_eq, ExpspaceHardness.numberTerm_eq]
        rw [hpat, hout, ← hRp]
        exact ExpspaceHardness.bufRun_replace v R _ hv
          (ExpspaceHardness.descPatterns_anti _) [] _ rest
          (by simp [ExpspaceHardness.descPattern])
          ((ExpspaceHardness.mem_descPatterns _ _).mpr ⟨_, _, rfl⟩)
      · have hrep : ExpspaceHardness.replaceDesc (Formula.atom (Atom.rel P ts)) =
            Formula.atom (Atom.rel P ts) := ExpspaceHardness.replaceAtom_rel P ts h
        rw [hrep, htok]
        have hgrow : v ([] ++ [Token.rel]) = true :=
          (hv _).mpr ⟨ExpspaceHardness.descPattern (e Name.desc) .x .x,
            (ExpspaceHardness.mem_descPatterns _ _).mpr ⟨_, _, rfl⟩, ⟨_, rfl⟩,
            by simp [ExpspaceHardness.descPattern]⟩
        rw [List.cons_append, ExpspaceHardness.bufRun_grow v R [] Token.rel _ hgrow]
        refine ExpspaceHardness.bufRun_keep v R _ hv hR ([] ++ [Token.rel]) _ rest
          (Or.inr hgrow) ?_ ?_
        · intro tk hx
          refine ExpspaceHardness.descPatterns_head _ tk ?_
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
          rcases hx with hx | ⟨u, _, rfl⟩ | rfl
          · exact ExpspaceHardness.numTokens_ne_rel _ tk hx
          · exact ExpspaceHardness.varToken_ne_rel _
          · simp
        · intro p hp
          obtain ⟨s, t, rfl⟩ := (ExpspaceHardness.mem_descPatterns _ p).mp hp
          constructor
          · rintro ⟨z, hz⟩
            exact ExpspaceHardness.rel_not_pattern e he P ts h s t z [] (by simpa using hz)
          · rintro ⟨z, hz⟩
            exact ExpspaceHardness.rel_not_pattern e he P ts h s t [] z (by simpa using hz.symm)

/-- A function computable in polynomial time sends the code of a numbered formula to the code
of the formula with every atom `s ↓⁺ t` replaced by `s ≺₁ t ∧ t ≺₂ s`: split the word into
tokens, rewrite the tokens of these atoms by a sequential transducer, and write the tokens
back in bits. -/
theorem ExpspaceHardness.polyTime_replace {α : Type} (e : Name α → ℕ)
    (he : Function.Injective e) :
    ∃ T : Word → Word, PolyTime T ∧ ∀ φ : Fm α,
      T (code (number e Empty.elim φ)) =
        code (number e Empty.elim (ExpspaceHardness.replaceDesc φ)) := by
  obtain ⟨v, R, hv, hR, hRp⟩ := ExpspaceHardness.exists_table (e Name.desc)
  have hlen : ∀ b, v b = true → b.length ≤ (numTokens (e Name.desc)).length + 3 := by
    intro b hb
    obtain ⟨p, hp, hpre, hne⟩ := (hv b).mp hb
    obtain ⟨s, t, rfl⟩ := (ExpspaceHardness.mem_descPatterns _ p).mp hp
    have h₁ := hpre.length_le
    have h₂ : b.length ≠ (ExpspaceHardness.descPattern (e Name.desc) s t).length :=
      fun h => hne (hpre.eq_of_length h)
    rw [ExpspaceHardness.length_descPattern] at h₁ h₂
    omega
  let K := (numTokens (e Name.desc)).length + 3
  let step : {l : List Token // l.length ≤ K} → Token → {l : List Token // l.length ≤ K} :=
    fun s tk => ⟨(ExpspaceHardness.bufStep v s.1 tk).take K, List.length_take_le K _⟩
  let out : {l : List Token // l.length ≤ K} → Token → List Token :=
    fun s tk => ExpspaceHardness.bufOut v R s.1 tk
  let fin : {l : List Token // l.length ≤ K} → List Token := fun s => s.1
  have hsim : ∀ (w : List Token) (s : {l : List Token // l.length ≤ K}),
      PolyTimeClosure.transduce step out fin s w = ExpspaceHardness.bufRun v R s.1 w := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons tk w ih =>
      intro s
      have hstep : (step s tk).1 = ExpspaceHardness.bufStep v s.1 tk := by
        change (ExpspaceHardness.bufStep v s.1 tk).take K = _
        refine List.take_of_length_le ?_
        unfold ExpspaceHardness.bufStep
        split
        · exact hlen _ (by assumption)
        · simp
      change out s tk ++ PolyTimeClosure.transduce step out fin (step s tk) w =
        ExpspaceHardness.bufOut v R s.1 tk ++
          ExpspaceHardness.bufRun v R (ExpspaceHardness.bufStep v s.1 tk) w
      rw [ih, hstep]
  let _ : Fintype Token := StepsOnTokens.tokFintype
  have : Finite {l : List Token // l.length ≤ K} := (List.finite_length_le Token K).to_subtype
  have : Fintype {l : List Token // l.length ≤ K} := Fintype.ofFinite _
  have h₁ : PolyTime StepsOnTokens.dec := StepsOnTokens.pt_dec
  have h₂ : PolyTime (PolyTimeClosure.transduce step out fin ⟨[], Nat.zero_le K⟩) :=
    PolyTimeClosure.polyTime_transduce step out fin _
  have h₃ : PolyTime (List.flatMap Token.bits) := PolyTimeClosure.polyTime_flatMap Token.bits
  refine ⟨_, PolyTimeBasics.polyTime_comp (PolyTimeBasics.polyTime_comp h₁ h₂) h₃, fun φ => ?_⟩
  change List.flatMap Token.bits (PolyTimeClosure.transduce step out fin ⟨[], Nat.zero_le K⟩
    (StepsOnTokens.dec (code (number e Empty.elim φ)))) = _
  rw [StepsOnTokens.dec_code, hsim]
  have h := ExpspaceHardness.bufRun_tokens e he v R hv hR hRp φ []
  rw [List.append_nil] at h
  change List.flatMap Token.bits (ExpspaceHardness.bufRun v R []
    (tokens (number e Empty.elim φ))) = _
  rw [h]
  change List.flatMap Token.bits (tokens (number e Empty.elim
    (ExpspaceHardness.replaceDesc φ)) ++ []) = _
  rw [List.append_nil]
  rfl

/-- Paper: "and it is computable in polynomial time."
Paper uses: none
The paper states this without proof. The evident argument: the replacement is a rewriting of
the tokens of the atoms `s ↓⁺ t` in the code, done by a transducer with a bounded buffer. -/
theorem ExpspaceHardness.step4 {α Γ : Type} (e : Name α → ℕ) (he : Function.Injective e)
    (N : List Γ → ℕ) (F : List Γ → Fm α)
    (hpoly : PolyTime (fun u : List Γ =>
      code (number e Empty.elim (Formula.and (phiTree (N u)) (F u))))) :
    PolyTime (fun u : List Γ => code (ExpspaceHardness.psi e (N u) (F u))) := by
  obtain ⟨T, hT, hTφ⟩ := ExpspaceHardness.polyTime_replace e he
  exact PolyTimeBasics.polyTime_of_eq (PolyTimeBasics.polyTime_comp hpoly hT) fun u => hTφ _

/-- Paper: "If $\mathcal{M}$ accepts $u$, equipping the expansion of $\mathfrak{A}$ from
Lemma 5.3(ii) with the orders of Lemma 5.4 yields a finite ordered model of $\psi_u$."
Paper uses: Lax238815.DescOrders.desc_orders
The expansion of Lemma 5.3(ii) is a hypothesis here; that lemma is applied in the main
proof, which passes on its parts.
The hypothesis `hθ` holds for `φ_{M,u}` by the fact of Lemma 5.3 that it is an
`FO²`-sentence over `σ_enc ∪ σ_aux`, which has no order symbol. -/
theorem ExpspaceHardness.step5 {α : Type} (e : Name α → ℕ) (he : Function.Injective e)
    (N : ℕ) (θ : Fm α) (hθ : θ ∈ (FO2 ∅ : Set (Fm α))) (hexp : TreeExpansion N θ) :
    FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e N θ) := by
  obtain ⟨P, hP⟩ := hexp
  obtain ⟨le₁, le₂, h₁, h₂, hdesc⟩ := Lax238815.DescOrders.desc_orders N
  obtain ⟨b₀⟩ := ExpspaceHardness.nonempty_cell N
  refine ⟨Cell N, ExpspaceHardness.finite_cell N, ⟨b₀⟩,
    ExpspaceHardness.orderedStruct e (expandBy (configTree N) P) le₁ le₂ b₀, ⟨?_, ?_⟩,
    fun g => ?_⟩
  · intro i hi
    rcases hi with hi | hi
    · obtain rfl : i = 1 := by injection hi
      exact h₁
    · obtain rfl : i = 2 := by injection hi
      exact h₂
  · intro i hi
    rcases hi with hi | hi <;> cases hi
  · have hno : ∀ o s t, Atom.ord o s t ∈ (Formula.and (phiTree N) θ : Fm α).atoms → False := by
      rintro o s t (h | h)
      · exact (ExpspaceHardness.nice_phiTree N).2.2 _ h
      · exact hθ.1.2 ⟨s, t, h⟩
    exact (ExpspaceHardness.sat_replace e (expandBy (configTree N) P)
      (ExpspaceHardness.orderedStruct e (expandBy (configTree N) P) le₁ le₂ b₀)
      (fun P' ts _ => ⟨fun ⟨p, hp, h⟩ => he hp ▸ h, fun h => ⟨P', rfl, h⟩⟩)
      hdesc (Formula.and (phiTree N) θ) (fun o s t h => (hno o s t h).elim) g).2 (hP g)

/-- Paper: "Conversely, interpreting $\downarrow^{+}$ by $x \prec_1 y \land y \prec_2 x$ in a
finite ordered model of $\psi_u$ yields a model as in Lemma 5.3(iii), by Lemma 5.4;"
Paper uses: Lax238815.DescOrders.desc_transitive
The conclusion is the condition of Lemma 5.3(iii); that lemma is applied in the main
proof. -/
theorem ExpspaceHardness.step6 {α : Type} (e : Name α → ℕ) (N : ℕ) (θ : Fm α)
    (hmodel : FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e N θ)) :
    TransitiveModel N θ := by
  obtain ⟨B, hfin, hne, 𝔅, hord, hmod⟩ := hmodel
  refine ⟨B, hfin, hne, ExpspaceHardness.descStruct e 𝔅, ?_, ?_⟩
  · intro a b c hab hbc
    exact @Lax238815.DescOrders.desc_transitive ℕ ℕ B hfin hne 𝔅
      (hord.1 1 (by simp)) (hord.1 2 (by simp)) a b c hab hbc
  · intro g
    exact (ExpspaceHardness.sat_replace e (ExpspaceHardness.descStruct e 𝔅) 𝔅
      (fun P ts h => by rw [ExpspaceHardness.descStruct_rel e 𝔅 P ts h])
      (fun a b => ExpspaceHardness.sat_descBy 𝔅 (asg a b) Term.x Term.y)
      _ (fun _ _ _ _ => rfl) g).1 (hmod g)

/--
---
conclusion: Lax238815.ExpspaceHardness.expspace_hardness_unary
assumptions:
  - Lax238815.AlternatingTime.alternating_time
  - Lax238815.Runs.runs
  - Lax238815.DescOrders.desc_orders
  - Lax238815.DescOrders.desc_transitive
---
The proof of the theorem; the paper covers this statement by the clause "whose other symbols
are unary" of the third sentence of that proof: the sentence `ψ_u` to which an input `u` is
sent has no constants and only unary predicates, and it has a finite ordered model if and
only if the machine accepts `u`.
Not in the paper: the machine is taken for each language of `ExpSpace`, as in the proof of
the theorem.
-/
theorem ExpspaceHardness.expspace_hardness_unary :
    Hard EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2}) := by
  -- not in the paper: the paper takes one machine with an ExpSpace-hard acceptance problem;
  -- AExpTime = ExpSpace gives a machine for each language of ExpSpace, so the reduction is
  -- given for each language A of ExpSpace, with a machine that accepts A
  intro A hA
  -- paper: "As AExpTime = ExpSpace, some alternating Turing machine M with a single tape,
  -- working in time 2^{n^k}, has an ExpSpace-hard acceptance problem."
  obtain ⟨M, ι, k, hk, hM, hacc⟩ := Lax238815Proofs.ExpspaceHardness.step1 A hA
  -- paper: "Given an input u, let ψ_u arise from φ_tree ∧ φ_{M,u} (Lemma 5.3) by replacing
  -- every atom t ↓⁺ t', with t, t' ∈ {x, y}, by t ≺₁ t' ∧ t' ≺₂ t."
  obtain ⟨r, α, _, F, e, he, hpoly, hF⟩ := Lax238815Proofs.ExpspaceHardness.step2 M k hk hM
  -- paper: "Then ψ_u is an FO²[{⪯₁, ⪯₂}]-sentence whose other symbols are unary,"
  have hsent : ∀ u : List M.Letter,
      ExpspaceHardness.psi e (u.length ^ k + r) (F u) ∈
          (FO2 {OrdSym.le 1, OrdSym.le 2} : Set (Formula ℕ ℕ)) ∧
        (ExpspaceHardness.psi e (u.length ^ k + r) (F u)).UnaryAuxiliary :=
    fun u => Lax238815Proofs.ExpspaceHardness.step3 e (u.length ^ k + r) (F u) (hF u).1
      (hF u).2.1
  -- paper: "and it is computable in polynomial time."
  have hcomp : PolyTime (fun u : List M.Letter =>
      code (ExpspaceHardness.psi e (u.length ^ k + r) (F u))) :=
    Lax238815Proofs.ExpspaceHardness.step4 e he (fun u => u.length ^ k + r) F hpoly
  -- paper: "If M accepts u, equipping the expansion of 𝔄 from Lemma 5.3(ii) with the orders
  -- of Lemma 5.4 yields a finite ordered model of ψ_u."
  have hsound : ∀ u : List M.Letter, M.Accepts u →
      FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e (u.length ^ k + r) (F u)) :=
    fun u hu => Lax238815Proofs.ExpspaceHardness.step5 e he (u.length ^ k + r) (F u)
      (hF u).1 ((hF u).2.2.1.1 hu)
  -- paper: "Conversely, interpreting ↓⁺ by x ≺₁ y ∧ y ≺₂ x in a finite ordered model of ψ_u
  -- yields a model as in Lemma 5.3(iii), by Lemma 5.4;"
  have hconv : ∀ u : List M.Letter,
      FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e (u.length ^ k + r) (F u)) →
        TransitiveModel (u.length ^ k + r) (F u) :=
    fun u => Lax238815Proofs.ExpspaceHardness.step6 e (u.length ^ k + r) (F u)
  -- paper: "hence M accepts u."
  have hence : ∀ u : List M.Letter,
      FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e (u.length ^ k + r) (F u)) →
        M.Accepts u :=
    fun u h => (hF u).2.2.1.2 ((hF u).2.2.2.2 (hconv u h))
  -- not in the paper: an input word is first written in the letters of the machine, and a
  -- code belongs to the problem exactly if its sentence is a yes-instance
  refine ⟨fun w => code (ExpspaceHardness.psi e ((w.map ι).length ^ k + r) (F (w.map ι))),
    ?_, fun w => ?_⟩
  · exact Lax238815Proofs.PolyTimeBasics.polyTime_comp (f := List.map ι)
      (Lax238815Proofs.PolyTimeBasics.polyTime_map ι) hcomp
  · rw [hacc w]
    unfold unaryFinSatProblem
    rw [Lax238815Proofs.CodeFacts.mem_problem_code]
    exact ⟨fun h => ⟨(hsent (w.map ι)).1, (hsent (w.map ι)).2, hsound (w.map ι) h⟩,
      fun h => hence (w.map ι) h.2.2⟩

/--
---
conclusion: Lax238815.ExpspaceHardness.expspace_hardness
assumptions:
  - Lax238815.AlternatingTime.alternating_time
  - Lax238815.Runs.runs
  - Lax238815.DescOrders.desc_orders
  - Lax238815.DescOrders.desc_transitive
---
Not in the paper: the machine is taken for each language `A` of `ExpSpace`, one that accepts
`A` and works in time `2^(n^k)`, not once with an `ExpSpace`-hard acceptance problem. An
input `u` is sent to the sentence `ψ_u`, which is `φ_tree ∧ φ_{M,u}` of the lemma on runs with
`↓⁺` replaced by `x ≺₁ y ∧ y ≺₂ x`; by the lemma on descendants and the lemma on runs, `ψ_u`
has a finite ordered model if and only if the machine accepts `u`.
-/
theorem ExpspaceHardness : Hard EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2}) := by
  -- not in the paper: the paper takes one machine with an ExpSpace-hard acceptance problem;
  -- AExpTime = ExpSpace gives a machine for each language of ExpSpace, so the reduction is
  -- given for each language A of ExpSpace, with a machine that accepts A
  intro A hA
  -- paper: "As AExpTime = ExpSpace, some alternating Turing machine M with a single tape,
  -- working in time 2^{n^k}, has an ExpSpace-hard acceptance problem."
  obtain ⟨M, ι, k, hk, hM, hacc⟩ := Lax238815Proofs.ExpspaceHardness.step1 A hA
  -- paper: "Given an input u, let ψ_u arise from φ_tree ∧ φ_{M,u} (Lemma 5.3) by replacing
  -- every atom t ↓⁺ t', with t, t' ∈ {x, y}, by t ≺₁ t' ∧ t' ≺₂ t."
  obtain ⟨r, α, _, F, e, he, hpoly, hF⟩ := Lax238815Proofs.ExpspaceHardness.step2 M k hk hM
  -- paper: "Then ψ_u is an FO²[{⪯₁, ⪯₂}]-sentence whose other symbols are unary,"
  have hsent : ∀ u : List M.Letter,
      ExpspaceHardness.psi e (u.length ^ k + r) (F u) ∈
          (FO2 {OrdSym.le 1, OrdSym.le 2} : Set (Formula ℕ ℕ)) ∧
        (ExpspaceHardness.psi e (u.length ^ k + r) (F u)).UnaryAuxiliary :=
    fun u => Lax238815Proofs.ExpspaceHardness.step3 e (u.length ^ k + r) (F u) (hF u).1
      (hF u).2.1
  -- paper: "and it is computable in polynomial time."
  have hcomp : PolyTime (fun u : List M.Letter =>
      code (ExpspaceHardness.psi e (u.length ^ k + r) (F u))) :=
    Lax238815Proofs.ExpspaceHardness.step4 e he (fun u => u.length ^ k + r) F hpoly
  -- paper: "If M accepts u, equipping the expansion of 𝔄 from Lemma 5.3(ii) with the orders
  -- of Lemma 5.4 yields a finite ordered model of ψ_u."
  have hsound : ∀ u : List M.Letter, M.Accepts u →
      FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e (u.length ^ k + r) (F u)) :=
    fun u hu => Lax238815Proofs.ExpspaceHardness.step5 e he (u.length ^ k + r) (F u)
      (hF u).1 ((hF u).2.2.1.1 hu)
  -- paper: "Conversely, interpreting ↓⁺ by x ≺₁ y ∧ y ≺₂ x in a finite ordered model of ψ_u
  -- yields a model as in Lemma 5.3(iii), by Lemma 5.4;"
  have hconv : ∀ u : List M.Letter,
      FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e (u.length ^ k + r) (F u)) →
        TransitiveModel (u.length ^ k + r) (F u) :=
    fun u => Lax238815Proofs.ExpspaceHardness.step6 e (u.length ^ k + r) (F u)
  -- paper: "hence M accepts u."
  have hence : ∀ u : List M.Letter,
      FinSat {OrdSym.le 1, OrdSym.le 2} (ExpspaceHardness.psi e (u.length ^ k + r) (F u)) →
        M.Accepts u :=
    fun u h => (hF u).2.2.1.2 ((hF u).2.2.2.2 (hconv u h))
  -- not in the paper: an input word is first written in the letters of the machine, and a
  -- code belongs to the problem exactly if its sentence is a yes-instance
  refine ⟨fun w => code (ExpspaceHardness.psi e ((w.map ι).length ^ k + r) (F (w.map ι))),
    ?_, fun w => ?_⟩
  · exact Lax238815Proofs.PolyTimeBasics.polyTime_comp (f := List.map ι)
      (Lax238815Proofs.PolyTimeBasics.polyTime_map ι) hcomp
  · rw [hacc w]
    unfold finSatProblem
    rw [Lax238815Proofs.CodeFacts.mem_problem_code]
    exact ⟨fun h => ⟨(hsent (w.map ι)).1, hsound (w.map ι) h⟩,
      fun h => hence (w.map ι) h.2⟩

end Lax238815Proofs
