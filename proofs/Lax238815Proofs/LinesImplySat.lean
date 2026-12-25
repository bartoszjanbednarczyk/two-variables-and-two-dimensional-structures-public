import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Lax238815.LinesImplySat
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.LineFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Gluing processing lines into a model

Lemma 6.8: if processing lines `λ₁, …, λ_k` satisfy the gluing rules, then the sentence `φ` in
Scott normal form has a finite model. The paper's proof first renames the elements so that each
has a single interval of occurrence. It then shows that every distinguished element `aᵢ` is
below the lines from `λᵢ` on and above the earlier ones, and that every element of a line is
some `aᵢ`. The model has the domain `{a₁, …, a_k}`, ordered vertically by the index and
horizontally by an injection into `ℚ` built line by line. Elements that occur together in a
line take their `2`-type from it, and a pair `aᵢ, aⱼ` that never occurs together takes the
`2`-type of `aᵢ` and an extremal element of `λᵢ₊₁` that has the `1`-type of `aⱼ` and lies on
the same side of `aᵢ`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures Lax238815.Types
open Lax238815.ScottNormalForm Lax238815.ProcessingLine Lax238815.GluingRules

variable {ν κ V : Type}

/-- The gluing rules for a sequence of lines given by its length `k` and the function `L`: the
paper's `λ₁, …, λ_k` are `L 0, …, L (k - 1)`. There is at least one line, each is a processing
line, the first is initial, the last is final, and (G1)–(G4) hold for consecutive lines. -/
def LinesImplySat.Rules {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) : Prop :=
  0 < k ∧ (∀ i, i < k → IsProcessingLine χ χs (L i)) ∧ Initial (L 0) ∧ Final (L (k - 1)) ∧
    ∀ i, i + 1 < k → Glue χ χs (L i) (L (i + 1))

/-- Every element has a single interval of occurrence: the lines that contain it form an
interval. -/
def LinesImplySat.OneInterval (k : ℕ) (L : ℕ → Line ν κ V) : Prop :=
  ∀ b i r j, i ≤ r → r ≤ j → j < k → b ∈ (L i).dom → b ∈ (L j).dom → b ∈ (L r).dom

/-- The order `⪯₁` of the model: `b ⪯₁ c` if and only if `𝐱(b) ≤ 𝐱(c)`. -/
def LinesImplySat.byX (x : V → ℚ) (b c : V) : Prop := x b ≤ x c

/-- The elements of `1`-type `α` among the distinguished elements of `L 0, …, L i`, where the
`1`-type of `(L j).a` is the one it has in `L j`. As `L i` is the paper's `λᵢ₊₁`, these
distinguished elements are the paper's `a₁, …, aᵢ₊₁`. -/
def LinesImplySat.Low {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (L : ℕ → Line ν κ V) (i : ℕ) (α : Set (Atom ν κ)) : Set V :=
  {b | ∃ j, j ≤ i ∧ b = (L j).a ∧ tp1 O (scott χ χs) (L j).str (L j).a = α}

/-- The elements of `1`-type `α` among the distinguished elements of `L (i + 1), …, L (k - 1)`,
where the `1`-type of `(L j).a` is the one it has in `L j`. As `L i` is the paper's `λᵢ₊₁`,
these distinguished elements are the paper's `aᵢ₊₂, …, a_k`. -/
def LinesImplySat.High {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) (i : ℕ) (α : Set (Atom ν κ)) : Set V :=
  {b | ∃ j, i < j ∧ j < k ∧ b = (L j).a ∧ tp1 O (scott χ χs) (L j).str (L j).a = α}

/-- The distinguished elements `aᵢ` and `aⱼ` occur together in a line. -/
def LinesImplySat.Together (k : ℕ) (L : ℕ → Line ν κ V) (i j : ℕ) : Prop :=
  ∃ r, r < k ∧ (L i).a ∈ (L r).dom ∧ (L j).a ∈ (L r).dom

/-- The element `b` of the line `λᵢ₊₁` can stand for `aⱼ` next to `aᵢ`: it has the `1`-type of
`aⱼ`, the pair `aᵢ, b` is ordered by `⪯₁` in `λᵢ₊₁` as the pair `aᵢ, aⱼ` is by `𝐱`, the
element `b` is strictly above `aᵢ` in `λᵢ₊₁` without being its `S₂`-successor, and `χ` holds
in `λᵢ₊₁` at the pair in both orders. -/
def LinesImplySat.Fits {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (L : ℕ → Line ν κ V) (x : V → ℚ) (i j : ℕ) (b : V) : Prop :=
  b ∈ (L (i + 1)).dom ∧
  tp1 O (scott χ χs) (L (i + 1)).str b = tp1 O (scott χ χs) (L j).str (L j).a ∧
  ((L (i + 1)).str.ord (.le 1) (L i).a b ↔ x (L i).a ≤ x (L j).a) ∧
  ((L (i + 1)).str.ord (.le 1) b (L i).a ↔ x (L j).a ≤ x (L i).a) ∧
  strict ((L (i + 1)).str.ord (.le 2)) (L i).a b ∧
  ¬ (L (i + 1)).str.ord (.succ 2) (L i).a b ∧
  (L (i + 1)).str.Sat (asg (L i).a b) χ ∧ (L (i + 1)).str.Sat (asg b (L i).a) χ

/-- The line from which the pair `aᵢ, aⱼ` with `i < j` takes its `2`-type: a line that contains
both elements if there is one, and `λᵢ₊₁` otherwise. -/
noncomputable def LinesImplySat.pairLine (k : ℕ) (L : ℕ → Line ν κ V) (i j : ℕ) : ℕ :=
  haveI := Classical.propDecidable (LinesImplySat.Together k L i j)
  if h : LinesImplySat.Together k L i j then Classical.choose h else i + 1

/-- The element that stands for `aⱼ` in the line from which the pair `aᵢ, aⱼ` with `i < j`
takes its `2`-type: `aⱼ` itself if the two occur together in a line, and the picked element
`b` of `λᵢ₊₁` otherwise. -/
noncomputable def LinesImplySat.pairSnd (k : ℕ) (L : ℕ → Line ν κ V) (pick : ℕ → ℕ → V)
    (i j : ℕ) : V :=
  haveI := Classical.propDecidable (LinesImplySat.Together k L i j)
  if LinesImplySat.Together k L i j then (L j).a else pick i j

/-- The structure `𝔄` glued from the lines. Its domain `{a₁, …, a_k}` is given by the indices
`0, …, k - 1` of the lines, the index `i` standing for the distinguished element of `L i`.

* "set `aᵢ ≺₂ aⱼ` for all `i < j`, so that `S₂` consists of the pairs `(aᵢ, aᵢ₊₁)`":
  `⪯₂` is the order of the indices and `S₂` relates `i` and `i + 1`.
* "let `b ⪯₁ c` if and only if `𝐱(b) ≤ 𝐱(c)`": `⪯₁` compares the values of `x`.
* "set `tp^𝔄(aᵢ) := tp^{λᵢ}(aᵢ)`": a predicate holds of `aᵢ`, and of the pair `aᵢ, aᵢ`, as it
  does in `λᵢ`.
* "if `a, b ∈ Pᵢ`, then `tp^𝔄(a, b) = tp^{λᵢ}(a, b)`" and
  "`tp^𝔄(aᵢ, aⱼ) := tp^{λᵢ₊₁}(aᵢ, b)`": for `i < j`, a predicate holds of the pair `aᵢ, aⱼ`
  (in either order) as it does of the pair `aᵢ, pairSnd i j` in the line `pairLine i j`.

The predicates of other arities, the constants and the other distinguished symbols do not
matter. -/
noncomputable def LinesImplySat.model (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) : Struct ν κ (Fin k) where
  rel := fun P ts =>
    match ts with
    | [i] => (L i).str.rel P [(L i).a]
    | [i, j] =>
      if i = j then (L i).str.rel P [(L i).a, (L i).a]
      else if i < j then
        (L (LinesImplySat.pairLine k L i j)).str.rel P
          [(L i).a, LinesImplySat.pairSnd k L pick i j]
      else
        (L (LinesImplySat.pairLine k L j i)).str.rel P
          [LinesImplySat.pairSnd k L pick j i, (L j).a]
    | _ => False
  const := fun _ => ⟨0, hk⟩
  ord := fun o i j =>
    (o = .le 1 ∧ x (L i).a ≤ x (L j).a) ∨ (o = .le 2 ∧ i ≤ j) ∨
      (o = .succ 2 ∧ (i : ℕ) + 1 = j)

/-- Not in the paper: the strict part of a linear order on a set is transitive.

Paper uses: none -/
theorem LinesImplySat.strict_trans {X : Set V} {le : V → V → Prop} (h : IsLinOrdOn X le)
    {a b c : V} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (h1 : strict le a b)
    (h2 : strict le b c) : strict le a c :=
  ⟨h.trans a ha b hb c hc h1.1 h2.1, fun hca => h1.2 (h.trans b hb c hc a ha h2.1 hca)⟩

/-- A list of terms that are all variables is the image of a list of variables. -/
theorem LinesImplySat.list_vars (ts : List (Term κ)) (h : ∀ t ∈ ts, ∃ v, t = Term.var v) :
    ∃ vs : List Var, ts = vs.map Term.var := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    obtain ⟨v, rfl⟩ := h t (by simp)
    obtain ⟨vs, rfl⟩ := ih (fun t ht => h t (by simp [ht]))
    exact ⟨v :: vs, rfl⟩

/-- Two assignments into two structures that match on equalities, on the distinguished symbols
and on the predicates of a constant-free `φ` give the same truth value to every atom over the
signature of `φ`. -/
theorem LinesImplySat.holdsAtom_iff {A B : Type} {φ : Formula ν κ} (hφc : φ.consts = ∅)
    (𝔄 : Struct ν κ A) (𝔅 : Struct ν κ B) (g : Var → A) (g' : Var → B)
    (hE : ∀ v w, g v = g w ↔ g' v = g' w)
    (hO : ∀ o ∈ O, ∀ v w, 𝔄.ord o (g v) (g w) ↔ 𝔅.ord o (g' v) (g' w))
    (hR : ∀ p ∈ φ.preds, ∀ vs : List Var, vs.length = p.2 →
      (𝔄.rel p.1 (vs.map g) ↔ 𝔅.rel p.1 (vs.map g')))
    (α : Atom ν κ) (hα : α ∈ sigAtoms O φ Set.univ) :
    𝔄.HoldsAtom g α ↔ 𝔅.HoldsAtom g' α := by
  obtain ⟨hsig, hcs, -⟩ := hα
  rw [hφc] at hcs
  have hvar : ∀ t ∈ α.terms, ∃ v, t = Term.var v := by
    intro t ht
    cases t with
    | var v => exact ⟨v, rfl⟩
    | const c0 => exact absurd (hcs ⟨_, ht, Set.mem_singleton c0⟩) (Set.notMem_empty _)
  cases α with
  | eq s t =>
    obtain ⟨v, rfl⟩ := hvar s (by simp [Atom.terms])
    obtain ⟨w, rfl⟩ := hvar t (by simp [Atom.terms])
    exact hE v w
  | ord o s t =>
    obtain ⟨v, rfl⟩ := hvar s (by simp [Atom.terms])
    obtain ⟨w, rfl⟩ := hvar t (by simp [Atom.terms])
    exact hO o hsig v w
  | rel P ts =>
    obtain ⟨vs, rfl⟩ : ∃ vs : List Var, ts = vs.map Term.var :=
      LinesImplySat.list_vars ts hvar
    have h := hR (P, (vs.map Term.var).length) hsig vs (by simp)
    simpa [Struct.HoldsAtom, Struct.val, List.map_map, Function.comp_def] using h

/-- Pairs with the same truth values of the atoms over the signature have the same
`2`-type. -/
theorem LinesImplySat.tp2_eq_of_atoms {A B : Type} {φ : Formula ν κ} {𝔄 : Struct ν κ A}
    {𝔅 : Struct ν κ B} {a b : A} {a' b' : B}
    (h : ∀ α ∈ sigAtoms O φ Set.univ, 𝔄.HoldsAtom (asg a b) α ↔ 𝔅.HoldsAtom (asg a' b') α) :
    tp2 O φ 𝔄 a b = tp2 O φ 𝔅 a' b' := by
  ext α
  exact and_congr_right (fun hα => h α hα)

/-- Pairs with the same `2`-type give the same truth values to the atoms over the
signature. -/
theorem LinesImplySat.atoms_of_tp2_eq {A B : Type} {φ : Formula ν κ} {𝔄 : Struct ν κ A}
    {𝔅 : Struct ν κ B} {a b : A} {a' b' : B} (h : tp2 O φ 𝔄 a b = tp2 O φ 𝔅 a' b') :
    ∀ α ∈ sigAtoms O φ Set.univ, 𝔄.HoldsAtom (asg a b) α ↔ 𝔅.HoldsAtom (asg a' b') α := by
  intro α hα
  have h' := Set.ext_iff.mp h α
  exact ⟨fun hh => (h'.mp ⟨hα, hh⟩).2, fun hh => (h'.mpr ⟨hα, hh⟩).2⟩

/-- Elements with the same truth values of the atoms in `x` over the signature have the same
`1`-type. -/
theorem LinesImplySat.tp1_eq_of_atoms {A B : Type} {φ : Formula ν κ} {𝔄 : Struct ν κ A}
    {𝔅 : Struct ν κ B} {a : A} {a' : B}
    (h : ∀ α ∈ sigAtoms O φ {Var.x}, 𝔄.HoldsAtom (asg a a) α ↔ 𝔅.HoldsAtom (asg a' a') α) :
    tp1 O φ 𝔄 a = tp1 O φ 𝔅 a' := by
  ext α
  exact and_congr_right (fun hα => h α hα)

/-- Elements with the same `1`-type give the same truth values to the atoms in `x` over the
signature. -/
theorem LinesImplySat.atoms_of_tp1_eq {A B : Type} {φ : Formula ν κ} {𝔄 : Struct ν κ A}
    {𝔅 : Struct ν κ B} {a : A} {a' : B} (h : tp1 O φ 𝔄 a = tp1 O φ 𝔅 a') :
    ∀ α ∈ sigAtoms O φ {Var.x}, 𝔄.HoldsAtom (asg a a) α ↔ 𝔅.HoldsAtom (asg a' a') α := by
  intro α hα
  have h' := Set.ext_iff.mp h α
  exact ⟨fun hh => (h'.mp ⟨hα, hh⟩).2, fun hh => (h'.mpr ⟨hα, hh⟩).2⟩

/-- An atom in `x` over the signature is an atom over the signature. -/
theorem LinesImplySat.sigAtoms_x {φ : Formula ν κ} {α : Atom ν κ}
    (h : α ∈ sigAtoms O φ {Var.x}) : α ∈ sigAtoms O φ Set.univ :=
  ⟨h.1, h.2.1, Set.subset_univ _⟩

/-- Structures that induce the same substructure on a set give the same `2`-type to the pairs
of the set, over a constant-free signature. -/
theorem LinesImplySat.tp2_eq_of_sameOn {φ : Formula ν κ} (hφc : φ.consts = ∅) {X : Set V}
    {𝔄 𝔅 : Struct ν κ V} (h : SameOn φ X 𝔄 𝔅) {b c : V} (hb : b ∈ X) (hc : c ∈ X) :
    tp2 O φ 𝔄 b c = tp2 O φ 𝔅 b c := by
  have hg : ∀ v, asg b c v ∈ X := fun v => by cases v <;> assumption
  refine LinesImplySat.tp2_eq_of_atoms
    (LinesImplySat.holdsAtom_iff hφc 𝔄 𝔅 (asg b c) (asg b c) (fun _ _ => Iff.rfl)
      (fun o ho v w => h.2 o ho _ (hg v) _ (hg w)) (fun p hp vs hlen => ?_))
  refine h.1 p hp _ (by simpa using hlen) (fun t ht => ?_)
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
  exact hg v

/-- The `1`-type of an element is determined by the `2`-type of the pair of the element with
itself. -/
theorem LinesImplySat.tp1_eq_of_tp2_eq {A B : Type} {φ : Formula ν κ} {𝔄 : Struct ν κ A}
    {𝔅 : Struct ν κ B} {a : A} {a' : B} (h : tp2 O φ 𝔄 a a = tp2 O φ 𝔅 a' a') :
    tp1 O φ 𝔄 a = tp1 O φ 𝔅 a' :=
  LinesImplySat.tp1_eq_of_atoms (fun α hα =>
    LinesImplySat.atoms_of_tp2_eq h α (LinesImplySat.sigAtoms_x hα))

/-- Lines of a sequence that satisfies the gluing rules induce the same substructure on their
common elements, if every element has a single interval of occurrence. -/
theorem LinesImplySat.sameOn_le {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} {k : ℕ}
    {L : ℕ → Line ν κ V} (hR : LinesImplySat.Rules χ χs k L)
    (hI : LinesImplySat.OneInterval k L) :
    ∀ i j, i ≤ j → j < k →
      SameOn (scott χ χs) ((L i).dom ∩ (L j).dom) (L i).str (L j).str := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩
  | succ j hij ih =>
    intro hjk
    have hG := (hR.2.2.2.2 j hjk).G2_same
    have ih' := ih (Nat.lt_of_succ_lt hjk)
    have hmid : ∀ b, b ∈ (L i).dom ∩ (L (j + 1)).dom → b ∈ (L j).dom := fun b hb =>
      hI b i j (j + 1) hij (Nat.le_succ j) hjk hb.1 hb.2
    refine ⟨fun p hp ts hlen hts => ?_, fun o ho b hb c hc => ?_⟩
    · exact (ih'.1 p hp ts hlen (fun t ht => ⟨(hts t ht).1, hmid t (hts t ht)⟩)).trans
        (hG.1 p hp ts hlen (fun t ht => ⟨hmid t (hts t ht), (hts t ht).2⟩))
    · exact (ih'.2 o ho b ⟨hb.1, hmid b hb⟩ c ⟨hc.1, hmid c hc⟩).trans
        (hG.2 o ho b ⟨hmid b hb, hb.2⟩ c ⟨hmid c hc, hc.2⟩)

/-- Any two lines induce the same substructure on their common elements. -/
theorem LinesImplySat.sameOn_any {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} {k : ℕ}
    {L : ℕ → Line ν κ V} (hR : LinesImplySat.Rules χ χs k L)
    (hI : LinesImplySat.OneInterval k L) (i j : ℕ) (hi : i < k) (hj : j < k) :
    SameOn (scott χ χs) ((L i).dom ∩ (L j).dom) (L i).str (L j).str := by
  rcases le_total i j with h | h
  · exact LinesImplySat.sameOn_le hR hI i j h hj
  · have h' := LinesImplySat.sameOn_le hR hI j i h hi
    exact ⟨fun p hp ts hlen hts =>
        (h'.1 p hp ts hlen (fun t ht => ⟨(hts t ht).2, (hts t ht).1⟩)).symm,
      fun o ho b hb c hc => (h'.2 o ho b ⟨hb.2, hb.1⟩ c ⟨hc.2, hc.1⟩).symm⟩

/-- Not in the paper: the `1`-type that an element realises in a processing line is a `1`-type
over the signature of `φ`, that is, it is realised in a finite ordered structure. The paper
takes `tp^λ(b) ∈ α_φ` for granted.

Paper uses: none -/
theorem LinesImplySat.realised_type {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) {ℓ : Line ν κ V} (hℓ : IsProcessingLine χ χs ℓ) {b : V}
    (hb : b ∈ ℓ.dom) : tp1 O (scott χ χs) ℓ.str b ∈ oneTypes O (scott χ χs) := by
  -- the one-element structure on `b`
  let 𝔘 : Struct ν κ Unit :=
    ⟨fun P ts => ℓ.str.rel P (ts.map fun _ => b), fun _ => (),
      fun o _ _ => ∃ i, o = OrdSym.le i⟩
  have hlin : IsLinOrd (fun _ _ : Unit => True) :=
    ⟨fun _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ _ _ => trivial, fun _ _ => Or.inl trivial⟩
  have hord : Ordered O 𝔘 := by
    refine ⟨fun i _ => ?_, fun i _ => ⟨fun _ _ => True, hlin, ?_, fun _ => ?_⟩⟩
    · have : 𝔘.ord (.le i) = fun _ _ => True := by
        funext _ _; exact eq_true ⟨i, rfl⟩
      rw [this]; exact hlin
    · funext _ _
      simp [𝔘, succOf, strict]
    · funext _ _; exact (eq_true ⟨i, rfl⟩).symm
  refine ⟨Unit, inferInstance, inferInstance, 𝔘, (), hord, ?_⟩
  refine LinesImplySat.tp1_eq_of_atoms (fun α hα => ?_)
  have hg : ∀ v, asg b b v = b := fun v => by cases v <;> rfl
  refine LinesImplySat.holdsAtom_iff hφ.2.2.2.1 ℓ.str 𝔘 (asg b b) (asg () ())
    (fun v w => ?_) (fun o ho v w => ?_) (fun p _ vs _ => ?_) α (LinesImplySat.sigAtoms_x hα)
  · rw [hg v, hg w]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [hg v, hg w]
    rcases ho with rfl | rfl | rfl
    · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => hℓ.L1_le₁.refl b hb⟩
    · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => hℓ.L1_le₂.refl b hb⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := (hℓ.L1_succ b hb b hb h).1
        exact absurd h'.1 h'.2
      · obtain ⟨i, hi⟩ := h
        cases hi
  · have : vs.map (asg b b) = (vs.map (asg () ())).map (fun _ => b) := by
      rw [List.map_map]
      exact List.map_congr_left (fun v _ => hg v)
    rw [this]

/-- Not in the paper: the elements of the first lines are finitely many, as every line is
finite.

Paper uses: none -/
theorem LinesImplySat.placed_finite {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (k : ℕ) (L : ℕ → Line ν κ V) (hline : ∀ i, i < k → IsProcessingLine χ χs (L i)) (n : ℕ)
    (hn : n < k) : {b | ∃ i, i ≤ n ∧ b ∈ (L i).dom}.Finite := by
  have h : {b | ∃ i, i ≤ n ∧ b ∈ (L i).dom} = ⋃ i ∈ Set.Iic n, (L i).dom := by
    ext b; simp
  rw [h]
  exact Set.Finite.biUnion (Set.finite_Iic n)
    (fun i hi => (hline i (lt_of_le_of_lt hi hn)).finite)

/-- The line `ℓ` with every element `b` renamed to the pair of `b` and the number `cnt b`. -/
def LinesImplySat.rename {U : Type} (ℓ : Line ν κ U) (cnt : U → ℕ) : Line ν κ (U × ℕ) where
  str :=
    { rel := fun P ts => ℓ.str.rel P (ts.map Prod.fst)
      const := fun c => (ℓ.str.const c, 0)
      ord := fun o u v => ℓ.str.ord o u.1 v.1 }
  dom := {v | v.1 ∈ ℓ.dom ∧ v.2 = cnt v.1}
  a := (ℓ.a, cnt ℓ.a)
  B := fun δ η => {v | v.1 ∈ ℓ.B δ η ∧ v.2 = cnt v.1}
  wst := fun v => {w | w.1 ∈ ℓ.wst v.1 ∧ w.2 = cnt w.1}

/-- The renamed copies of the elements of `X`. -/
def LinesImplySat.lift {U : Type} (cnt : U → ℕ) (X : Set U) : Set (U × ℕ) :=
  {v | v.1 ∈ X ∧ v.2 = cnt v.1}

/-- The renamed copies of the elements of `X` form the image of `X` under the renaming. -/
theorem LinesImplySat.lift_eq_image {U : Type} (cnt : U → ℕ) (X : Set U) :
    LinesImplySat.lift cnt X = (fun b => (b, cnt b)) '' X := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨v.1, h1, Prod.ext rfl h2.symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨hb, rfl⟩

/-- Renaming keeps the number of elements. -/
theorem LinesImplySat.lift_ncard {U : Type} (cnt : U → ℕ) (X : Set U) :
    (LinesImplySat.lift cnt X).ncard = X.ncard := by
  rw [LinesImplySat.lift_eq_image]
  exact Set.ncard_image_of_injective X (fun b c h => congrArg Prod.fst h)

/-- Renamed copies with the same original are equal. -/
theorem LinesImplySat.lift_ext {U : Type} (cnt : U → ℕ) {X Y : Set U} {v w : U × ℕ}
    (hv : v ∈ LinesImplySat.lift cnt X) (hw : w ∈ LinesImplySat.lift cnt Y) (h : v.1 = w.1) :
    v = w :=
  Prod.ext h (hv.2.trans ((congrArg cnt h).trans hw.2.symm))

/-- Two renamings that agree on `X` give the same copies of `X`. -/
theorem LinesImplySat.lift_congr {U : Type} {cnt cnt' : U → ℕ} {X : Set U}
    (h : ∀ b ∈ X, cnt b = cnt' b) : LinesImplySat.lift cnt X = LinesImplySat.lift cnt' X := by
  ext v
  exact and_congr_right (fun hv => by rw [h v.1 hv])

/-- The copies of a union are the union of the copies. -/
theorem LinesImplySat.lift_union {U : Type} (cnt : U → ℕ) (X Y : Set U) :
    LinesImplySat.lift cnt (X ∪ Y) = LinesImplySat.lift cnt X ∪ LinesImplySat.lift cnt Y := by
  ext v
  constructor
  · rintro ⟨h | h, h2⟩
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h, h2⟩
  · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
    · exact ⟨Or.inl h, h2⟩
    · exact ⟨Or.inr h, h2⟩

/-- The extremal elements of the copies are the copies of the extremal elements. -/
theorem LinesImplySat.lift_extremal {U : Type} (cnt : U → ℕ) (le : U → U → Prop) (n : ℕ)
    (η : Extreme) (X : Set U) :
    extremal (fun u v : U × ℕ => le u.1 v.1) n η (LinesImplySat.lift cnt X) =
      LinesImplySat.lift cnt (extremal le n η X) := by
  cases η
  · ext v
    have hset : {c : U × ℕ | c ∈ LinesImplySat.lift cnt X ∧
        strict (fun u v : U × ℕ => le u.1 v.1) c v} =
        LinesImplySat.lift cnt {c | c ∈ X ∧ strict le c v.1} := by
      ext c
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hset, LinesImplySat.lift_ncard] at h3
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [hset, LinesImplySat.lift_ncard]
      exact h3
  · ext v
    have hset : {c : U × ℕ | c ∈ LinesImplySat.lift cnt X ∧
        strict (fun u v : U × ℕ => le u.1 v.1) v c} =
        LinesImplySat.lift cnt {c | c ∈ X ∧ strict le v.1 c} := by
      ext c
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hset, LinesImplySat.lift_ncard] at h3
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [hset, LinesImplySat.lift_ncard]
      exact h3

/-- A linear order on `X` gives a linear order on the copies of `X`. -/
theorem LinesImplySat.lift_linOrd {U : Type} (cnt : U → ℕ) {X : Set U} {le : U → U → Prop}
    (h : IsLinOrdOn X le) :
    IsLinOrdOn (LinesImplySat.lift cnt X) (fun u v : U × ℕ => le u.1 v.1) :=
  ⟨fun a ha => h.refl a.1 ha.1,
    fun a ha b hb hab hba =>
      LinesImplySat.lift_ext cnt ha hb (h.antisymm a.1 ha.1 b.1 hb.1 hab hba),
    fun a ha b hb c hc => h.trans a.1 ha.1 b.1 hb.1 c.1 hc.1,
    fun a ha b hb => h.total a.1 ha.1 b.1 hb.1⟩

/-- A pair of renamed elements gives the atoms over a constant-free signature the truth values
of the pair of the originals, if the two renamed elements are equal whenever their originals
are. -/
theorem LinesImplySat.rename_atoms {U : Type} {φ : Formula ν κ} (hφc : φ.consts = ∅)
    (ℓ : Line ν κ U) (cnt : U → ℕ) (v w : U × ℕ) (hvw : v.1 = w.1 → v = w) :
    ∀ α ∈ sigAtoms O φ Set.univ,
      ((LinesImplySat.rename ℓ cnt).str.HoldsAtom (asg v w) α ↔
        ℓ.str.HoldsAtom (asg v.1 w.1) α) := by
  have hfst : ∀ z : Var, (asg v w z).1 = asg v.1 w.1 z := fun z => by cases z <;> rfl
  refine LinesImplySat.holdsAtom_iff hφc _ _ _ _ (fun z z' => ?_) (fun o _ z z' => ?_)
    (fun p _ vs _ => ?_)
  · cases z <;> cases z'
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => congrArg Prod.fst h, hvw⟩
    · exact ⟨fun h => congrArg Prod.fst h, fun h => (hvw h.symm).symm⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · show ℓ.str.ord o (asg v w z).1 (asg v w z').1 ↔ ℓ.str.ord o (asg v.1 w.1 z) (asg v.1 w.1 z')
    rw [hfst, hfst]
  · show ℓ.str.rel p.1 ((vs.map (asg v w)).map Prod.fst) ↔ ℓ.str.rel p.1 (vs.map (asg v.1 w.1))
    have hcomp : (Prod.fst ∘ asg v w) = asg v.1 w.1 := funext hfst
    rw [List.map_map, hcomp]

/-- A renamed element has the `1`-type of its original. -/
theorem LinesImplySat.rename_tp1 {U : Type} {φ : Formula ν κ} (hφc : φ.consts = ∅)
    (ℓ : Line ν κ U) (cnt : U → ℕ) (v : U × ℕ) :
    tp1 O φ (LinesImplySat.rename ℓ cnt).str v = tp1 O φ ℓ.str v.1 :=
  LinesImplySat.tp1_eq_of_atoms (fun α hα =>
    LinesImplySat.rename_atoms hφc ℓ cnt v v (fun _ => rfl) α (LinesImplySat.sigAtoms_x hα))

/-- A quantifier-free formula over the signature holds at a pair of renamed elements exactly
when it holds at the pair of the originals. -/
theorem LinesImplySat.rename_sat {U : Type} {φ : Formula ν κ} (hφc : φ.consts = ∅)
    (hO : φ.ordSyms ⊆ O) (ℓ : Line ν κ U) (cnt : U → ℕ) (v w : U × ℕ)
    (hvw : v.1 = w.1 → v = w) (ψ : Formula ν κ) (hq : ψ.QuantifierFree)
    (hsub : ψ.atoms ⊆ φ.atoms) :
    (LinesImplySat.rename ℓ cnt).str.Sat (asg v w) ψ ↔ ℓ.str.Sat (asg v.1 w.1) ψ :=
  FormulaFacts.qf_sat_congr _ _ _ _ ψ hq (fun α hα =>
    LinesImplySat.rename_atoms hφc ℓ cnt v w hvw α (FormulaFacts.atom_in_sig hO (hsub hα)))

/-- The copies of `X` of a given `1`-type are the copies of the elements of `X` of that
type. -/
theorem LinesImplySat.rename_ofType {U : Type} {φ : Formula ν κ} (hφc : φ.consts = ∅)
    (ℓ : Line ν κ U) (cnt : U → ℕ) (α : Set (Atom ν κ)) (X : Set U) :
    (LinesImplySat.rename ℓ cnt).ofType φ α (LinesImplySat.lift cnt X) =
      LinesImplySat.lift cnt (ℓ.ofType φ α X) := by
  ext v
  show (v ∈ LinesImplySat.lift cnt X ∧ tp1 O φ (LinesImplySat.rename ℓ cnt).str v = α) ↔
    ((v.1 ∈ X ∧ tp1 O φ ℓ.str v.1 = α) ∧ v.2 = cnt v.1)
  rw [LinesImplySat.rename_tp1 hφc]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- The extremal copies in the renamed line are the copies of the extremal elements. -/
theorem LinesImplySat.rename_extreme {U : Type} (ℓ : Line ν κ U) (cnt : U → ℕ) (n : ℕ)
    (η : Extreme) (X : Set U) :
    (LinesImplySat.rename ℓ cnt).extreme n η (LinesImplySat.lift cnt X) =
      LinesImplySat.lift cnt (ℓ.extreme n η X) :=
  LinesImplySat.lift_extremal cnt (ℓ.str.ord (.le 1)) n η X

/-- The two sides of the renamed line are the copies of the two sides. -/
theorem LinesImplySat.rename_side {U : Type} (ℓ : Line ν κ U) (cnt : U → ℕ) (δ : Side) :
    (LinesImplySat.rename ℓ cnt).side δ = LinesImplySat.lift cnt (ℓ.side δ) := by
  cases δ
  · ext v
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  · ext v
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- A renamed processing line is a processing line. -/
theorem LinesImplySat.rename_line {U : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) {ℓ : Line ν κ U}
    (hℓ : IsProcessingLine χ χs ℓ) (cnt : U → ℕ) :
    IsProcessingLine χ χs (LinesImplySat.rename ℓ cnt) := by
  have hφc := hφ.2.2.2.1
  have hOsub : (scott χ χs).ordSyms ⊆ O := hφ.2.2.1.1.2
  have hext : ∀ {v w : U × ℕ}, v ∈ LinesImplySat.lift cnt ℓ.dom →
      w ∈ LinesImplySat.lift cnt ℓ.dom → v.1 = w.1 → v = w :=
    fun hv hw h => LinesImplySat.lift_ext cnt hv hw h
  refine
    { finite := ?_
      a_mem := ⟨hℓ.a_mem, rfl⟩
      B_sub := fun δ η v hv => ⟨hℓ.B_sub δ η hv.1, hv.2⟩
      wst_sub := fun v hv w hw =>
        ⟨⟨(hℓ.wst_sub v.1 hv.1 hw.1).1, hw.2⟩, fun h => (hℓ.wst_sub v.1 hv.1 hw.1).2
          (Set.mem_singleton_iff.mpr (congrArg Prod.fst (Set.mem_singleton_iff.mp h)))⟩
      wst_card := fun v hv => ?_
      L1_le₁ := LinesImplySat.lift_linOrd cnt hℓ.L1_le₁
      L1_le₂ := LinesImplySat.lift_linOrd cnt hℓ.L1_le₂
      L1_one := fun v hv =>
        (LinesImplySat.rename_sat hφc hOsub ℓ cnt v v (fun _ => rfl) χ hφ.1
          (FormulaFacts.atoms_chi χ χs)).mpr (hℓ.L1_one v.1 hv.1)
      L1_two := fun v hv w hw hne =>
        (LinesImplySat.rename_sat hφc hOsub ℓ cnt v w (hext hv hw) χ hφ.1
          (FormulaFacts.atoms_chi χ χs)).mpr
          (hℓ.L1_two v.1 hv.1 w.1 hw.1 (fun h => hne (hext hv hw h)))
      L1_succ := fun v hv w hw h =>
        ⟨(hℓ.L1_succ v.1 hv.1 w.1 hw.1 h).1, fun ⟨d, hd, h1, h2⟩ =>
          (hℓ.L1_succ v.1 hv.1 w.1 hw.1 h).2 ⟨d.1, hd.1, h1, h2⟩⟩
      L2 := fun α hα δ η => ?_
      L3 := fun t => ?_ }
  · show (LinesImplySat.lift cnt ℓ.dom).Finite
    rw [LinesImplySat.lift_eq_image]
    exact hℓ.finite.image _
  · show (LinesImplySat.lift cnt (ℓ.wst v.1)).ncard ≤ m
    rw [LinesImplySat.lift_ncard]
    exact hℓ.wst_card v.1 hv.1
  · show (LinesImplySat.rename ℓ cnt).ofType (scott χ χs) α (LinesImplySat.lift cnt (ℓ.B δ η)) =
      (LinesImplySat.rename ℓ cnt).extreme (m + 1) η
        ((LinesImplySat.rename ℓ cnt).ofType (scott χ χs) α ((LinesImplySat.rename ℓ cnt).side δ))
    rw [LinesImplySat.rename_side, LinesImplySat.rename_ofType hφc,
      LinesImplySat.rename_ofType hφc, LinesImplySat.rename_extreme, hℓ.L2 α hα δ η]
  · obtain ⟨w, hw, hsat⟩ := hℓ.L3 t
    refine ⟨(w, cnt w), ⟨hw, rfl⟩,
      (LinesImplySat.rename_sat hφc hOsub ℓ cnt (ℓ.a, cnt ℓ.a) (w, cnt w) (fun h => ?_) (χs t)
        (hφ.2.1 t) (FormulaFacts.atoms_chis χ χs t)).mpr hsat⟩
    have h' : ℓ.a = w := h
    rw [h']

/-- Renaming keeps a line initial. -/
theorem LinesImplySat.rename_initial {U : Type} {ℓ : Line ν κ U} (cnt : U → ℕ)
    (h : Initial ℓ) : Initial (LinesImplySat.rename ℓ cnt) := by
  have hb : (LinesImplySat.rename ℓ cnt).below = LinesImplySat.lift cnt ℓ.below :=
    LinesImplySat.rename_side ℓ cnt Side.below
  have h' : ℓ.below = {ℓ.a} := h
  show (LinesImplySat.rename ℓ cnt).below = {(LinesImplySat.rename ℓ cnt).a}
  rw [hb, h']
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v.1 = ℓ.a := Set.mem_singleton_iff.mp h1
    exact Set.mem_singleton_iff.mpr (Prod.ext h3 (h2.trans (congrArg cnt h3)))
  · intro hv
    rw [Set.mem_singleton_iff.mp hv]
    exact ⟨Set.mem_singleton _, rfl⟩

/-- Renaming keeps a line final. -/
theorem LinesImplySat.rename_final {U : Type} {ℓ : Line ν κ U} (cnt : U → ℕ)
    (h : Final ℓ) : Final (LinesImplySat.rename ℓ cnt) := by
  have hb : (LinesImplySat.rename ℓ cnt).above = LinesImplySat.lift cnt ℓ.above :=
    LinesImplySat.rename_side ℓ cnt Side.above
  have h' : ℓ.above = ∅ := h
  show (LinesImplySat.rename ℓ cnt).above = ∅
  rw [hb, h']
  ext v
  exact ⟨fun hv => absurd hv.1 (Set.notMem_empty _), fun hv => absurd hv (Set.notMem_empty _)⟩

/-- Renaming keeps the rules (G1)–(G4) for two consecutive lines, if the two renamings agree
on the elements of the second line. -/
theorem LinesImplySat.rename_glue {U : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) {ℓ ℓ' : Line ν κ U}
    (hℓ' : IsProcessingLine χ χs ℓ') (hG : Glue χ χs ℓ ℓ') {cnt cnt' : U → ℕ}
    (hc : ∀ b ∈ ℓ'.dom, cnt' b = cnt b) :
    Glue χ χs (LinesImplySat.rename ℓ cnt) (LinesImplySat.rename ℓ' cnt') := by
  have hφc := hφ.2.2.2.1
  have ha' : ℓ'.a ∈ ℓ'.dom := hℓ'.a_mem
  have hcc : ∀ X : Set U, X ⊆ ℓ'.dom → LinesImplySat.lift cnt' X = LinesImplySat.lift cnt X :=
    fun X hX => LinesImplySat.lift_congr (fun b hb => hc b (hX hb))
  have hcross : ∀ α, crossing (scott χ χs) (LinesImplySat.rename ℓ cnt)
      (LinesImplySat.rename ℓ' cnt') α =
      LinesImplySat.lift cnt' (crossing (scott χ χs) ℓ ℓ' α) := by
    intro α
    ext v
    show (v = (LinesImplySat.rename ℓ' cnt').a ∧
        tp1 O (scott χ χs) (LinesImplySat.rename ℓ cnt).str (LinesImplySat.rename ℓ' cnt').a = α) ↔
      ((v.1 = ℓ'.a ∧ tp1 O (scott χ χs) ℓ.str ℓ'.a = α) ∧ v.2 = cnt' v.1)
    rw [LinesImplySat.rename_tp1 hφc]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨⟨rfl, h⟩, rfl⟩
    · rintro ⟨⟨h1, h⟩, h2⟩
      exact ⟨Prod.ext h1 (h2.trans (congrArg cnt' h1)), h⟩
  have hcr : ∀ α, crossing (scott χ χs) ℓ ℓ' α ⊆ ℓ'.dom := by
    intro α b hb
    rw [hb.1]
    exact ha'
  refine
    { G1_mem :=
        ⟨⟨⟨hG.G1_mem.1.1, rfl⟩, ⟨hG.G1_mem.1.2, (hc _ hG.G1_mem.1.2).symm⟩⟩,
          ⟨⟨hG.G1_mem.2.1, hc _ ha'⟩, ⟨hG.G1_mem.2.2, rfl⟩⟩⟩
      G1_succ := hG.G1_succ
      G2_same :=
        ⟨fun p hp ts hlen hts => hG.G2_same.1 p hp (ts.map Prod.fst)
            (by rw [List.length_map]; exact hlen) (fun t ht => ?_),
          fun o ho b hb c hc' => hG.G2_same.2 o ho b.1 ⟨hb.1.1, hb.2.1⟩ c.1 ⟨hc'.1.1, hc'.2.1⟩⟩
      G2_wst := ?_
      G3_above := ?_
      G3_below := ?_
      G4_below := ?_
      G4_above := ?_ }
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hts u hu).1.1, (hts u hu).2.1⟩
  · intro v hv
    have hU := hG.G2_wst v.1 ⟨hv.1.1, hv.2.1⟩
    ext w
    have hw := Set.ext_iff.mp hU w.1
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 := hw.mp ⟨h1, h3⟩
      exact ⟨⟨h5.1, h4⟩, h5.2, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 := hw.mpr ⟨h1, h3⟩
      exact ⟨⟨h5.1, h4⟩, h5.2, h2⟩
  · rintro v ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hne : v.1 ≠ ℓ'.a := fun h => h4 (Set.mem_singleton_iff.mpr
      (Prod.ext h (h2.trans ((congrArg cnt h).trans (hc _ ha').symm))))
    have h5 := hG.G3_above ⟨⟨h1, h3⟩, fun h => hne (Set.mem_singleton_iff.mp h)⟩
    exact ⟨⟨h5.1, h2.trans (hc _ h5.1).symm⟩, h5.2⟩
  · rintro v ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hne : v.1 ≠ ℓ'.a := fun h => h4 (Set.mem_singleton_iff.mpr
      (Prod.ext h (h2.trans (congrArg cnt' h))))
    have h5 := hG.G3_below ⟨⟨h1, h3⟩, fun h => hne (Set.mem_singleton_iff.mp h)⟩
    exact ⟨⟨h5.1, h2.trans (hc _ h1)⟩, h5.2⟩
  · intro α hα η
    have hsub : ℓ'.ofType (scott χ χs) α (ℓ'.B .below η) ⊆ ℓ'.dom :=
      fun b hb => hℓ'.B_sub _ _ hb.1
    show (LinesImplySat.rename ℓ' cnt').ofType (scott χ χs) α
        (LinesImplySat.lift cnt' (ℓ'.B .below η)) =
      (LinesImplySat.rename ℓ cnt).extreme (m + 1) η
        ((LinesImplySat.rename ℓ cnt).ofType (scott χ χs) α
            (LinesImplySat.lift cnt (ℓ.B .below η)) ∪
          crossing (scott χ χs) (LinesImplySat.rename ℓ cnt) (LinesImplySat.rename ℓ' cnt') α)
    rw [hcross α, hcc _ (hcr α), LinesImplySat.rename_ofType hφc,
      LinesImplySat.rename_ofType hφc, ← LinesImplySat.lift_union,
      LinesImplySat.rename_extreme, hcc _ hsub, hG.G4_below α hα η]
  · intro α hα η
    have hsub : ℓ'.extreme (m + 1) η (ℓ'.ofType (scott χ χs) α (ℓ'.B .above η) ∪
        crossing (scott χ χs) ℓ ℓ' α) ⊆ ℓ'.dom := by
      intro b hb
      have hb' : b ∈ ℓ'.ofType (scott χ χs) α (ℓ'.B .above η) ∪
          crossing (scott χ χs) ℓ ℓ' α := by
        cases η
        · exact hb.1
        · exact hb.1
      rcases hb' with h | h
      · exact hℓ'.B_sub _ _ h.1
      · exact hcr α h
    show (LinesImplySat.rename ℓ cnt).ofType (scott χ χs) α
        (LinesImplySat.lift cnt (ℓ.B .above η)) =
      (LinesImplySat.rename ℓ' cnt').extreme (m + 1) η
        ((LinesImplySat.rename ℓ' cnt').ofType (scott χ χs) α
            (LinesImplySat.lift cnt' (ℓ'.B .above η)) ∪
          crossing (scott χ χs) (LinesImplySat.rename ℓ cnt) (LinesImplySat.rename ℓ' cnt') α)
    rw [hcross α, LinesImplySat.rename_ofType hφc, LinesImplySat.rename_ofType hφc,
      ← LinesImplySat.lift_union, LinesImplySat.rename_extreme, hG.G4_above α hα η,
      hcc _ hsub]

/-- The number of times the element `b` has left the sequence of lines before the line `i`:
the number of `l < i` with `b` in the line `l` and not in the line `l + 1`. -/
noncomputable def LinesImplySat.count {U : Type} (M : ℕ → Line ν κ U) : ℕ → U → ℕ
  | 0, _ => 0
  | i + 1, b =>
    haveI := Classical.propDecidable (b ∈ (M i).dom ∧ b ∉ (M (i + 1)).dom)
    if b ∈ (M i).dom ∧ b ∉ (M (i + 1)).dom then LinesImplySat.count M i b + 1
    else LinesImplySat.count M i b

/-- The count grows by one where the element leaves. -/
theorem LinesImplySat.count_succ_left {U : Type} (M : ℕ → Line ν κ U) (i : ℕ) {b : U}
    (h : b ∈ (M i).dom ∧ b ∉ (M (i + 1)).dom) :
    LinesImplySat.count M (i + 1) b = LinesImplySat.count M i b + 1 := by
  rw [LinesImplySat.count]
  exact if_pos h

/-- The count stays the same where the element does not leave. -/
theorem LinesImplySat.count_succ_stay {U : Type} (M : ℕ → Line ν κ U) (i : ℕ) {b : U}
    (h : ¬ (b ∈ (M i).dom ∧ b ∉ (M (i + 1)).dom)) :
    LinesImplySat.count M (i + 1) b = LinesImplySat.count M i b := by
  rw [LinesImplySat.count]
  exact if_neg h

/-- The count does not decrease along the sequence. -/
theorem LinesImplySat.count_mono {U : Type} (M : ℕ → Line ν κ U) (b : U) {i j : ℕ}
    (hij : i ≤ j) : LinesImplySat.count M i b ≤ LinesImplySat.count M j b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j _ ih =>
    by_cases h : b ∈ (M j).dom ∧ b ∉ (M (j + 1)).dom
    · rw [LinesImplySat.count_succ_left M j h]
      exact Nat.le_succ_of_le ih
    · rw [LinesImplySat.count_succ_stay M j h]
      exact ih

/-- After renaming every element by its count, every element has a single interval of
occurrence. -/
theorem LinesImplySat.rename_interval {U : Type} (M : ℕ → Line ν κ U) (k : ℕ) :
    LinesImplySat.OneInterval k
      (fun i => LinesImplySat.rename (M i) (LinesImplySat.count M i)) := by
  intro v i r j hir hrj _ hvi hvj
  have hvi' : v.1 ∈ (M i).dom ∧ v.2 = LinesImplySat.count M i v.1 := hvi
  have hvj' : v.1 ∈ (M j).dom ∧ v.2 = LinesImplySat.count M j v.1 := hvj
  have heq : LinesImplySat.count M i v.1 = LinesImplySat.count M j v.1 :=
    hvi'.2.symm.trans hvj'.2
  have hmem : ∀ l, i ≤ l → l ≤ j → v.1 ∈ (M l).dom := by
    intro l hil
    induction l, hil using Nat.le_induction with
    | base => exact fun _ => hvi'.1
    | succ l hil ih =>
      intro hlj
      by_contra hnot
      have h1 := LinesImplySat.count_succ_left M l ⟨ih (Nat.le_of_succ_le hlj), hnot⟩
      have h2 := LinesImplySat.count_mono M v.1 hil
      have h3 := LinesImplySat.count_mono M v.1 hlj
      omega
  have h2 := LinesImplySat.count_mono M v.1 hir
  have h3 := LinesImplySat.count_mono M v.1 hrj
  exact ⟨hmem r hir hrj, hvi'.2.trans (le_antisymm h2 (le_of_le_of_eq h3 heq.symm))⟩

/-- The renamed lines `L 0, …, L (k - 1)` over a new universe `V` of names satisfy the gluing
rules, and each of their elements has a single interval of occurrence.

Paper: "We rename every element apart in each of its intervals of occurrence. That is to say,
for each element~$\elb$ and each interval of occurrence $\lambda_i, \ldots, \lambda_j$, we
replace~$\elb$ with a fresh symbol, say~$\elb_{i,j}$, in $\lambda_i, \ldots, \lambda_j$. This
preserves the gluing rules, so we may speak of \emph{the} interval of occurrence of
an~element."
Paper uses: none -/
theorem LinesImplySat.step1 {ν κ U : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (ls : List (Line ν κ U)) (hls : Satisfied χ χs ls) :
    ∃ (V : Type) (k : ℕ) (L : ℕ → Line ν κ V),
      LinesImplySat.Rules χ χs k L ∧ LinesImplySat.OneInterval k L := by
  have hne := hls.nonempty
  have hk : 0 < ls.length := List.length_pos_of_ne_nil hne
  obtain ⟨M, hget⟩ : ∃ M : ℕ → Line ν κ U, ∀ i, i < ls.length → ls[i]? = some (M i) :=
    ⟨fun i => ls.getD i (ls.head hne), fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩
  have hM : ∀ i, i < ls.length → IsProcessingLine χ χs (M i) := fun i hi =>
    hls.lines _ (List.mem_of_getElem? (hget i hi))
  have hinit : Initial (M 0) :=
    hls.initial _ (by rw [List.head?_eq_getElem?]; exact hget 0 hk)
  have hfin : Final (M (ls.length - 1)) :=
    hls.final _ (by
      rw [List.getLast?_eq_getElem?]
      exact hget _ (Nat.sub_lt hk Nat.one_pos))
  have hglue : ∀ i, i + 1 < ls.length → Glue χ χs (M i) (M (i + 1)) := fun i hi =>
    hls.glue i _ _ (hget i (Nat.lt_of_succ_lt hi)) (hget (i + 1) hi)
  exact ⟨U × ℕ, ls.length, fun i => LinesImplySat.rename (M i) (LinesImplySat.count M i),
    ⟨hk, fun i hi => LinesImplySat.rename_line hφ (hM i hi) _,
      LinesImplySat.rename_initial _ hinit, LinesImplySat.rename_final _ hfin,
      fun i hi => LinesImplySat.rename_glue hφ (hM (i + 1) hi) (hglue i hi)
        (fun b hb => LinesImplySat.count_succ_stay M i (fun h => h.2 hb))⟩,
    LinesImplySat.rename_interval M ls.length⟩

/-- In a processing line with distinguished element `a`, an element `b ⪯₂ a` is strictly below
every `S₂`-successor `c` of `a`.

Paper: "and thus $\lambda_r \models \ela_i \less_2 \ela_{r+1}$ by~\ref{cond:validity}." The
same step is the first half of "$\elb \lesseq_2 \ela_l$ in~$\lambda_l$ implies
$\elb \less_2 \ela_{l+1}$ there by~\ref{cond:succession} and~\ref{cond:validity}, and hence
also in~$\lambda_{l+1}$ by~\ref{cond:agreement}."
Paper uses: none -/
theorem LinesImplySat.step2 {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {ℓ : Line ν κ V} (hℓ : IsProcessingLine χ χs ℓ) {b c : V} (hb : b ∈ ℓ.dom)
    (hc : c ∈ ℓ.dom) (h1 : ℓ.str.ord (.le 2) b ℓ.a) (hG1 : ℓ.str.ord (.succ 2) ℓ.a c) :
    strict (ℓ.str.ord (.le 2)) b c := by
  have hac := (hℓ.L1_succ ℓ.a hℓ.a_mem c hc hG1).1
  exact ⟨hℓ.L1_le₂.trans b hb ℓ.a hℓ.a_mem c hc h1 hac.1,
    fun hcb => hac.2 (hℓ.L1_le₂.trans c hc b hb ℓ.a hℓ.a_mem hcb h1)⟩

/-- Consecutive lines agree on `≺₂` between their common elements.

Paper: "Then, by~\ref{cond:agreement}, $\lambda_{r+1} \models \ela_i \less_2 \ela_{r+1}$ as
required." The same step is the second half of "$\elb \lesseq_2 \ela_l$ in~$\lambda_l$ implies
$\elb \less_2 \ela_{l+1}$ there by~\ref{cond:succession} and~\ref{cond:validity}, and hence
also in~$\lambda_{l+1}$ by~\ref{cond:agreement}."
Paper uses: none -/
theorem LinesImplySat.step3 {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {ℓ ℓ' : Line ν κ V} (hG : Glue χ χs ℓ ℓ') {b c : V} (hb : b ∈ ℓ.dom ∩ ℓ'.dom)
    (hc : c ∈ ℓ.dom ∩ ℓ'.dom) (h : strict (ℓ.str.ord (.le 2)) b c) :
    strict (ℓ'.str.ord (.le 2)) b c := by
  have hO : OrdSym.le 2 ∈ O := Or.inr (Or.inl rfl)
  exact ⟨(hG.G2_same.2 _ hO b hb c hc).mp h.1,
    fun h' => h.2 ((hG.G2_same.2 _ hO c hc b hb).mpr h')⟩

/-- A distinguished element `aᵢ` is above the line of every earlier line that contains it.

Paper: "We claim that $\ela_i$ is below the lines of $\lambda_i, \ldots, \lambda_l$ and above
those of $\lambda_j, \ldots, \lambda_{i-1}$. […] The \enquote{above} direction is similar."
Paper uses: none -/
theorem LinesImplySat.step4 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) (hR : LinesImplySat.Rules χ χs k L)
    (hI : LinesImplySat.OneInterval k L) :
    ∀ i r, r < i → i < k → (L i).a ∈ (L r).dom → (L i).a ∈ (L r).above := by
  obtain ⟨-, hline, -, -, hglue⟩ := hR
  intro i r hri hik
  obtain ⟨d, hd⟩ : ∃ d, r + d + 1 = i := ⟨i - 1 - r, by omega⟩
  induction d generalizing r with
  | zero =>
    intro _
    have hi : i = r + 1 := by omega
    subst hi
    have hG := hglue r hik
    exact ⟨hG.G1_mem.2.1,
      ((hline r (by omega)).L1_succ _ hG.G1_mem.1.1 _ hG.G1_mem.2.1 hG.G1_succ.1).1⟩
  | succ d ih =>
    intro hmem
    have hr1 : r + 1 < k := by omega
    have hG := hglue r hr1
    have hmem1 : (L i).a ∈ (L (r + 1)).dom :=
      hI (L i).a r (r + 1) i (by omega) (by omega) hik hmem (hline i hik).a_mem
    have h1 := ih (r + 1) (by omega) (by omega) hmem1
    have h2 := ((hline (r + 1) hr1).L1_succ _ hG.G1_mem.1.2 _ (hline (r + 1) hr1).a_mem
      hG.G1_succ.2).1
    have h3 := LinesImplySat.strict_trans (hline (r + 1) hr1).L1_le₂ hG.G1_mem.1.2
      (hline (r + 1) hr1).a_mem hmem1 h2 h1.2
    have hO : OrdSym.le 2 ∈ O := Or.inr (Or.inl rfl)
    have hs := hG.G2_same.2 _ hO
    exact ⟨hmem, (hs _ hG.G1_mem.1 _ ⟨hmem, hmem1⟩).mpr h3.1,
      fun h => h3.2 ((hs _ ⟨hmem, hmem1⟩ _ hG.G1_mem.1).mp h)⟩

/-- An element of a line has an interval of occurrence `λᵢ, …, λⱼ`: it occurs in these lines,
but neither in the line before `λᵢ` nor in the line after `λⱼ`, if there are such lines.

Paper: "Otherwise, let $\elb \notin \set{\ela_1, \ldots, \ela_k}$ have interval
$\lambda_i, \ldots, \lambda_j$."
Paper uses: none -/
theorem LinesImplySat.step5 (k : ℕ) (L : ℕ → Line ν κ V) (b : V) (i₀ : ℕ) (hi₀ : i₀ < k)
    (hb : b ∈ (L i₀).dom) :
    ∃ i j, i ≤ j ∧ j < k ∧ (∀ l, i ≤ l → l ≤ j → b ∈ (L l).dom) ∧
      (∀ i', i = i' + 1 → b ∉ (L i').dom) ∧ (j + 1 < k → b ∉ (L (j + 1)).dom) := by
  classical
  have hex : ∃ i, ∀ l, i ≤ l → l ≤ i₀ → b ∈ (L l).dom :=
    ⟨i₀, fun l h1 h2 => by rw [le_antisymm h2 h1]; exact hb⟩
  have hi := Nat.find_spec hex
  have hi_le : Nat.find hex ≤ i₀ :=
    Nat.find_min' hex (fun l h1 h2 => by rw [le_antisymm h2 h1]; exact hb)
  have hex2 : ∃ n, i₀ < n ∧ (n = k ∨ b ∉ (L n).dom) := ⟨k, hi₀, Or.inl rfl⟩
  have hn := Nat.find_spec hex2
  have hnk : Nat.find hex2 ≤ k := Nat.find_min' hex2 ⟨hi₀, Or.inl rfl⟩
  have hmin2 : ∀ l, i₀ < l → l < Nat.find hex2 → b ∈ (L l).dom := fun l h1 h2 => by
    have h := Nat.find_min hex2 h2
    by_contra hmem
    exact h ⟨h1, Or.inr hmem⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex2 = j + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (by omega)
  refine ⟨Nat.find hex, j, by omega, by omega, ?_, ?_, ?_⟩
  · intro l h1 h2
    by_cases hl : l ≤ i₀
    · exact hi l h1 hl
    · exact hmin2 l (by omega) (by omega)
  · intro i' hi' hmem
    have hlt : i' < Nat.find hex := by omega
    exact Nat.find_min hex hlt (fun l h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h]; exact hmem
      · exact hi l (by omega) h2)
  · intro hjk hmem
    rcases hn.2 with h | h
    · omega
    · rw [hj] at h; exact h hmem

/-- In a processing line with distinguished element `a` and an `S₂`-edge from `a` to `c`, an
element `d` strictly above `a` is an `S₂`-successor of `a` exactly when it is `c`.

Paper: "Thus, by~\ref{cond:validity}, $\lambda_{j} \models \pS_2(\ela_j, \ela_{l})$ exactly
when $l = j{+}1$."
Paper uses: none -/
theorem LinesImplySat.step6 {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {ℓ : Line ν κ V} (hℓ : IsProcessingLine χ χs ℓ) {c d : V} (hc : c ∈ ℓ.dom)
    (hd : d ∈ ℓ.dom) (h1 : strict (ℓ.str.ord (.le 2)) ℓ.a d)
    (hG1 : ℓ.str.ord (.succ 2) ℓ.a c) : ℓ.str.ord (.succ 2) ℓ.a d ↔ d = c := by
  constructor
  · intro hs
    by_contra hne
    have hsd := hℓ.L1_succ ℓ.a hℓ.a_mem d hd hs
    have hsc := hℓ.L1_succ ℓ.a hℓ.a_mem c hc hG1
    rcases hℓ.L1_le₂.total c hc d hd with hcd | hdc
    · exact hsd.2 ⟨c, hc, hsc.1, hcd,
        fun hdc => hne (hℓ.L1_le₂.antisymm d hd c hc hdc hcd)⟩
    · exact hsc.2 ⟨d, hd, h1, hdc,
        fun hcd => hne (hℓ.L1_le₂.antisymm d hd c hc hdc hcd)⟩
  · rintro rfl
    exact hG1

/-- In a processing line with distinguished element `a` and an `S₂`-edge from `c` to `a`, an
element `d ⪯₂ a` other than `a` is strictly below `a`, and `a` is its `S₂`-successor exactly
when it is `c`.

Paper: "The case $j < l \leqslant i$ is then symmetric."
Paper uses: none -/
theorem LinesImplySat.step7 {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {ℓ : Line ν κ V} (hℓ : IsProcessingLine χ χs ℓ) {c d : V} (hc : c ∈ ℓ.dom)
    (hd : d ∈ ℓ.dom) (h1 : ℓ.str.ord (.le 2) d ℓ.a) (hne : d ≠ ℓ.a)
    (hG1 : ℓ.str.ord (.succ 2) c ℓ.a) :
    strict (ℓ.str.ord (.le 2)) d ℓ.a ∧ (ℓ.str.ord (.succ 2) d ℓ.a ↔ d = c) := by
  have hstr : strict (ℓ.str.ord (.le 2)) d ℓ.a :=
    ⟨h1, fun h => hne (hℓ.L1_le₂.antisymm d hd ℓ.a hℓ.a_mem h1 h)⟩
  refine ⟨hstr, fun hs => ?_, ?_⟩
  · by_contra hne'
    have hsd := hℓ.L1_succ d hd ℓ.a hℓ.a_mem hs
    have hsc := hℓ.L1_succ c hc ℓ.a hℓ.a_mem hG1
    rcases hℓ.L1_le₂.total c hc d hd with hcd | hdc
    · exact hsc.2 ⟨d, hd,
        ⟨hcd, fun hdc => hne' (hℓ.L1_le₂.antisymm d hd c hc hdc hcd)⟩, hstr⟩
    · exact hsd.2 ⟨c, hc,
        ⟨hdc, fun hcd => hne' (hℓ.L1_le₂.antisymm d hd c hc hdc hcd)⟩, hsc.1⟩
  · rintro rfl
    exact hG1

/-- Any two lines agree on `≺₂` and on `S₂` between their common elements.

Paper: "By~\ref{cond:agreement} this is consistent throughout all $\lambda_i$ in which
$\ela_j$ and $\ela_l$ appear."
Paper uses: none -/
theorem LinesImplySat.step8 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) (hR : LinesImplySat.Rules χ χs k L)
    (hI : LinesImplySat.OneInterval k L) :
    ∀ i r, i < k → r < k → ∀ b ∈ (L i).dom ∩ (L r).dom, ∀ c ∈ (L i).dom ∩ (L r).dom,
      (strict ((L r).str.ord (.le 2)) b c → strict ((L i).str.ord (.le 2)) b c) ∧
        ((L r).str.ord (.succ 2) b c ↔ (L i).str.ord (.succ 2) b c) := by
  intro i r hi hr b hb c hc
  have hs := (LinesImplySat.sameOn_any hR hI i r hi hr).2
  have hO : OrdSym.le 2 ∈ O := Or.inr (Or.inl rfl)
  have hO' : OrdSym.succ 2 ∈ O := Or.inr (Or.inr rfl)
  exact ⟨fun h => ⟨(hs _ hO b hb c hc).mpr h.1, fun h' => h.2 ((hs _ hO c hc b hb).mp h')⟩,
    (hs _ hO' b hb c hc).symm⟩

/-- One more element is placed: a rational that is fresh, above the positions of the elements
before the new one and below those of the elements after it. -/
theorem LinesImplySat.fresh_between (lo hi F : Finset ℚ) (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    ∃ q : ℚ, q ∉ F ∧ (∀ a ∈ lo, a < q) ∧ ∀ b ∈ hi, q < b := by
  classical
  obtain ⟨q₀, h₀lo, h₀hi⟩ := Order.exists_between_finsets lo hi h
  obtain ⟨q₁, h₁lo, h₁hi⟩ := Order.exists_between_finsets (insert q₀ lo) hi (by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h₀hi b hb
    · exact h a ha b hb)
  have h01 : q₀ < q₁ := h₁lo q₀ (Finset.mem_insert_self q₀ lo)
  obtain ⟨q, hq, hqF⟩ := (Set.Ioo_infinite h01).exists_notMem_finset F
  exact ⟨q, hqF, fun a ha => lt_trans (h₀lo a ha) hq.1, fun b hb => lt_trans hq.2 (h₁hi b hb)⟩

/-- A placement `x` of a finite set `S` of elements that respects the order `⪯₁` of a
processing line on the elements of the line in `S` extends to the remaining elements of the
line, at fresh positions, so that it respects `⪯₁` on the whole line.

Paper: "As $\Q$ is dense, we can place the remaining elements of $\domP_{i+1}$ at fresh
positions so that $\bx$ respects the order of~$\lambda_{i+1}$."
Paper uses: none -/
theorem LinesImplySat.step9 {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {ℓ : Line ν κ V} (hℓ : IsProcessingLine χ χs ℓ) (S : Set V) (hS : S.Finite) (x : V → ℚ)
    (hinj : Set.InjOn x S)
    (hagree : ∀ b ∈ ℓ.dom ∩ S, ∀ c ∈ ℓ.dom ∩ S, (ℓ.str.ord (.le 1) b c ↔ x b ≤ x c)) :
    ∃ x' : V → ℚ, (∀ b ∈ S, x' b = x b) ∧ Set.InjOn x' (S ∪ ℓ.dom) ∧
      ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, (ℓ.str.ord (.le 1) b c ↔ x' b ≤ x' c) := by
  classical
  have hlin := hℓ.L1_le₁
  -- the elements of the line are placed one by one
  have key : ∀ T : Finset V, (↑T : Set V) ⊆ ℓ.dom →
      ∃ x' : V → ℚ, (∀ b ∈ S, x' b = x b) ∧ Set.InjOn x' (S ∪ ↑T) ∧
        ∀ b ∈ (ℓ.dom ∩ S) ∪ ↑T, ∀ c ∈ (ℓ.dom ∩ S) ∪ ↑T,
          (ℓ.str.ord (.le 1) b c ↔ x' b ≤ x' c) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨x, fun _ _ => rfl, ?_, ?_⟩
      · simpa using hinj
      · simpa using hagree
    | insert p T hpT ih =>
      intro hsub
      have hTsub : (↑T : Set V) ⊆ ℓ.dom := fun b hb => hsub (by simp [Finset.mem_coe.mp hb])
      have hp : p ∈ ℓ.dom := hsub (by simp)
      obtain ⟨x', hx'S, hx'inj, hx'⟩ := ih hTsub
      by_cases hpS : p ∈ S
      · refine ⟨x', hx'S, ?_, ?_⟩
        · have h : S ∪ ↑(insert p T) = S ∪ ↑T := by
            ext b; simp only [Set.mem_union, Finset.coe_insert, Set.mem_insert_iff]
            constructor
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact Or.inl hpS
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          rw [h]; exact hx'inj
        · have h : (ℓ.dom ∩ S) ∪ ↑(insert p T) = (ℓ.dom ∩ S) ∪ ↑T := by
            ext b; simp only [Set.mem_union, Finset.coe_insert, Set.mem_insert_iff]
            constructor
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact Or.inl ⟨hp, hpS⟩
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          rw [h]; exact hx'
      · -- the placed elements of the line
        have hDfin : ((ℓ.dom ∩ S) ∪ ↑T : Set V).Finite :=
          (hS.subset Set.inter_subset_right).union T.finite_toSet
        have hDdom : ∀ c ∈ (ℓ.dom ∩ S) ∪ (↑T : Set V), c ∈ ℓ.dom := by
          rintro c (hc | hc)
          · exact hc.1
          · exact hTsub hc
        have hDST : ∀ c ∈ (ℓ.dom ∩ S) ∪ (↑T : Set V), c ∈ S ∪ (↑T : Set V) := by
          rintro c (hc | hc)
          · exact Or.inl hc.2
          · exact Or.inr hc
        have hpD : p ∉ (ℓ.dom ∩ S) ∪ (↑T : Set V) := by
          rintro (h | h)
          · exact hpS h.2
          · exact hpT (Finset.mem_coe.mp h)
        have hSTfin : (S ∪ ↑T : Set V).Finite := hS.union T.finite_toSet
        obtain ⟨q, hqF, hqlo, hqhi⟩ := LinesImplySat.fresh_between
          ((hDfin.toFinset.filter fun c => ℓ.str.ord (.le 1) c p).image x')
          ((hDfin.toFinset.filter fun c => ℓ.str.ord (.le 1) p c).image x')
          (hSTfin.toFinset.image x') (by
            intro a ha b hb
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
            rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc hd
            have hcd : ℓ.str.ord (.le 1) c d :=
              hlin.trans c (hDdom c hc.1) p hp d (hDdom d hd.1) hc.2 hd.2
            have hne : c ≠ d := by
              rintro rfl
              exact hpD (hlin.antisymm c (hDdom c hc.1) p hp hc.2 hd.2 ▸ hc.1)
            exact lt_of_le_of_ne ((hx' c hc.1 d hd.1).mp hcd)
              (fun h => hne (hx'inj (hDST c hc.1) (hDST d hd.1) h)))
        have hq_ne : ∀ c ∈ S ∪ (↑T : Set V), x' c ≠ q := fun c hc h =>
          hqF (Finset.mem_image.mpr ⟨c, (Set.Finite.mem_toFinset hSTfin).mpr hc, h⟩)
        have hlo : ∀ c ∈ (ℓ.dom ∩ S) ∪ (↑T : Set V), ℓ.str.ord (.le 1) c p → x' c < q :=
          fun c hc h => hqlo _ (Finset.mem_image.mpr
            ⟨c, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hDfin).mpr hc, h⟩, rfl⟩)
        have hhi : ∀ c ∈ (ℓ.dom ∩ S) ∪ (↑T : Set V), ℓ.str.ord (.le 1) p c → q < x' c :=
          fun c hc h => hqhi _ (Finset.mem_image.mpr
            ⟨c, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hDfin).mpr hc, h⟩, rfl⟩)
        have hup : ∀ c, c ≠ p → Function.update x' p q c = x' c := fun c hc =>
          Function.update_of_ne hc q x'
        have hupp : Function.update x' p q p = q := Function.update_self p q x'
        refine ⟨Function.update x' p q, fun b hb => ?_, ?_, ?_⟩
        · rw [hup b (fun h => hpS (h ▸ hb))]; exact hx'S b hb
        · have hmem : ∀ b ∈ S ∪ (↑(insert p T) : Set V),
              b = p ∨ (b ≠ p ∧ b ∈ S ∪ (↑T : Set V)) := by
            intro b hb
            by_cases hbp : b = p
            · exact Or.inl hbp
            · refine Or.inr ⟨hbp, ?_⟩
              rcases hb with hb | hb
              · exact Or.inl hb
              · rw [Finset.coe_insert] at hb
                exact Or.inr (hb.resolve_left hbp)
          intro b hb c hc hbc
          rcases hmem b hb with rfl | ⟨hbp, hb'⟩ <;> rcases hmem c hc with rfl | ⟨hcp, hc'⟩
          · rfl
          · rw [hupp, hup c hcp] at hbc
            exact absurd hbc.symm (hq_ne c hc')
          · rw [hupp, hup b hbp] at hbc
            exact absurd hbc (hq_ne b hb')
          · rw [hup b hbp, hup c hcp] at hbc
            exact hx'inj hb' hc' hbc
        · have hmem : ∀ b ∈ (ℓ.dom ∩ S) ∪ (↑(insert p T) : Set V),
              b = p ∨ (b ≠ p ∧ b ∈ (ℓ.dom ∩ S) ∪ (↑T : Set V)) := by
            intro b hb
            by_cases hbp : b = p
            · exact Or.inl hbp
            · refine Or.inr ⟨hbp, ?_⟩
              rcases hb with hb | hb
              · exact Or.inl hb
              · rw [Finset.coe_insert] at hb
                exact Or.inr (hb.resolve_left hbp)
          intro b hb c hc
          rcases hmem b hb with rfl | ⟨hbp, hb'⟩ <;> rcases hmem c hc with rfl | ⟨hcp, hc'⟩
          · exact ⟨fun _ => le_rfl, fun _ => hlin.refl _ hp⟩
          · rw [hupp, hup c hcp]
            refine ⟨fun h => le_of_lt (hhi c hc' h), fun h => ?_⟩
            by_contra hnot
            have h' := hlo c hc' ((hlin.total _ hp c (hDdom c hc')).resolve_left hnot)
            exact absurd h (not_le_of_gt h')
          · rw [hupp, hup b hbp]
            refine ⟨fun h => le_of_lt (hlo b hb' h), fun h => ?_⟩
            by_contra hnot
            have h' := hhi b hb' ((hlin.total b (hDdom b hb') _ hp).resolve_left hnot)
            exact absurd h (not_le_of_gt h')
          · rw [hup b hbp, hup c hcp]
            exact hx' b hb' c hc'
  obtain ⟨x', hx'S, hx'inj, hx'⟩ := key hℓ.finite.toFinset (by simp)
  refine ⟨x', hx'S, ?_, fun b hb c hc => hx' b (Or.inr ?_) c (Or.inr ?_)⟩
  · simpa using hx'inj
  · simpa using hb
  · simpa using hc

/-- The elements of `X` with fewer than `n` elements of `X` strictly before them, for the
positions given by `f`. -/
def LinesImplySat.firstBy (f : V → ℚ) (n : ℕ) (X : Set V) : Set V :=
  {b | b ∈ X ∧ {c | c ∈ X ∧ f c < f b}.ncard < n}

/-- The leftmost elements in `𝐱` are the first ones by `𝐱`. -/
theorem LinesImplySat.extremal_min (x : V → ℚ) (n : ℕ) (X : Set V) :
    extremal (LinesImplySat.byX x) n .min X = LinesImplySat.firstBy x n X := by
  ext b
  simp only [extremal, LinesImplySat.firstBy, Set.mem_ofPred_eq, strict, LinesImplySat.byX,
    lt_iff_le_not_ge]

/-- The rightmost elements in `𝐱` are the first ones by `-𝐱`. -/
theorem LinesImplySat.extremal_max (x : V → ℚ) (n : ℕ) (X : Set V) :
    extremal (LinesImplySat.byX x) n .max X = LinesImplySat.firstBy (fun v => -x v) n X := by
  ext b
  simp only [extremal, LinesImplySat.firstBy, Set.mem_ofPred_eq, strict, LinesImplySat.byX,
    lt_iff_le_not_ge, neg_le_neg_iff]

/-- Extremal elements of a set inside a line are the same for `⪯₁` of the line and for `𝐱`, if
`𝐱` respects `⪯₁` on the line. -/
theorem LinesImplySat.extremal_congr {le : V → V → Prop} {x : V → ℚ} {P X : Set V}
    (hXP : X ⊆ P) (h : ∀ b ∈ P, ∀ c ∈ P, (le b c ↔ x b ≤ x c)) (n : ℕ) (η : Extreme) :
    extremal le n η X = extremal (LinesImplySat.byX x) n η X := by
  have hs : ∀ b ∈ X, ∀ c ∈ X, (strict le b c ↔ strict (LinesImplySat.byX x) b c) :=
    fun b hb c hc => by
      simp only [strict, LinesImplySat.byX, h b (hXP hb) c (hXP hc), h c (hXP hc) b (hXP hb)]
  cases η
  · ext b
    simp only [extremal, Set.mem_ofPred_eq]
    refine and_congr_right (fun hb => ?_)
    have h' : {c | c ∈ X ∧ strict le c b} = {c | c ∈ X ∧ strict (LinesImplySat.byX x) c b} := by
      ext c; exact and_congr_right (fun hc => hs c hc b hb)
    rw [h']
  · ext b
    simp only [extremal, Set.mem_ofPred_eq]
    refine and_congr_right (fun hb => ?_)
    have h' : {c | c ∈ X ∧ strict le b c} = {c | c ∈ X ∧ strict (LinesImplySat.byX x) b c} := by
      ext c; exact and_congr_right (fun hc => hs b hb c hc)
    rw [h']

/-- An element further to the right has more elements before it. -/
theorem LinesImplySat.rank_lt_of_lt {f : V → ℚ} {X : Set V} (hX : X.Finite) {b b' : V}
    (hb : b ∈ X) (h : f b < f b') :
    {c | c ∈ X ∧ f c < f b}.ncard < {c | c ∈ X ∧ f c < f b'}.ncard := by
  apply Set.ncard_lt_ncard
  · exact ⟨fun c hc => ⟨hc.1, lt_trans hc.2 h⟩, fun hsub => lt_irrefl _ (hsub ⟨hb, h⟩).2⟩
  · exact hX.subset (fun c hc => hc.1)

/-- If an element of a finite set `X` is not among its first `n` elements, then there are
exactly `n` first elements, all before it. -/
theorem LinesImplySat.firstBy_card {f : V → ℚ} {n : ℕ} {X : Set V} (hX : X.Finite)
    (hf : Set.InjOn f X) {b : V} (hb : b ∈ X) (hbE : b ∉ LinesImplySat.firstBy f n X) :
    (LinesImplySat.firstBy f n X).ncard = n ∧
      ∀ e ∈ LinesImplySat.firstBy f n X, f e < f b := by
  classical
  have hrb : n ≤ {c | c ∈ X ∧ f c < f b}.ncard := by
    by_contra h
    exact hbE ⟨hb, not_le.mp h⟩
  have hmono : ∀ v ∈ X, ∀ w, f v < f w →
      {c | c ∈ X ∧ f c < f v}.ncard < {c | c ∈ X ∧ f c < f w}.ncard :=
    fun v hv w h => LinesImplySat.rank_lt_of_lt hX hv h
  have hinj : Set.InjOn (fun v => {c | c ∈ X ∧ f c < f v}.ncard) X := by
    intro v hv w hw hvw
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hf hv hw h)) with h | h
    · exact absurd hvw (ne_of_lt (hmono v hv w h))
    · exact absurd hvw.symm (ne_of_lt (hmono w hw v h))
  have hlt : ∀ v ∈ X, {c | c ∈ X ∧ f c < f v}.ncard < X.ncard := fun v hv =>
    Set.ncard_lt_ncard ⟨fun c hc => hc.1, fun hsub => lt_irrefl _ (hsub hv).2⟩ hX
  have himg : (fun v => {c | c ∈ X ∧ f c < f v}.ncard) '' X = ↑(Finset.range X.ncard) := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨v, hv, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt v hv))
    · have h1 := Set.InjOn.ncard_image hinj
      have h2 : ((↑(Finset.range X.ncard) : Set ℕ)).ncard = X.ncard := by
        rw [Set.ncard_coe_finset, Finset.card_range]
      exact le_of_eq (h2.trans h1.symm)
    · exact (Finset.range X.ncard).finite_toSet
  have hE : (fun v => {c | c ∈ X ∧ f c < f v}.ncard) '' (LinesImplySat.firstBy f n X) =
      ↑(Finset.range n) := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hv.2)
    · intro ht
      have ht' : t < n := Finset.mem_range.mp (Finset.mem_coe.mp ht)
      have hmem : t ∈ (fun v => {c | c ∈ X ∧ f c < f v}.ncard) '' X := by
        rw [himg]
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (lt_of_lt_of_le ht' (le_trans hrb (le_of_lt (hlt b hb)))))
      obtain ⟨v, hv, rfl⟩ := hmem
      exact ⟨v, ⟨hv, ht'⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · have hinjE : Set.InjOn (fun v => {c | c ∈ X ∧ f c < f v}.ncard)
        (LinesImplySat.firstBy f n X) := hinj.mono (fun v hv => hv.1)
    rw [← Set.InjOn.ncard_image hinjE, hE, Set.ncard_coe_finset, Finset.card_range]
  · intro e he
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with h | h
    · have hbe : b = e := hf hb he.1 h
      subst hbe
      exact hbE he
    · exact absurd (lt_of_lt_of_le (lt_trans (hmono b hb e h) he.2) hrb) (lt_irrefl _)

/-- The first `n` elements of the first `n` elements of `X` together with `T` are the first `n`
elements of `X` together with `T`. -/
theorem LinesImplySat.firstBy_union {f : V → ℚ} {n : ℕ} {X T : Set V} (hX : X.Finite)
    (hT : T.Finite) (hf : Set.InjOn f X) :
    LinesImplySat.firstBy f n (LinesImplySat.firstBy f n X ∪ T) =
      LinesImplySat.firstBy f n (X ∪ T) := by
  have hsub : LinesImplySat.firstBy f n X ∪ T ⊆ X ∪ T :=
    Set.union_subset_union_left T (fun v hv => hv.1)
  have hfinY : (X ∪ T).Finite := hX.union hT
  ext b
  constructor
  · rintro ⟨hbZ, hrZ⟩
    refine ⟨hsub hbZ, lt_of_le_of_lt (Set.ncard_le_ncard ?_ ?_) hrZ⟩
    · rintro c ⟨hcY, hcb⟩
      refine ⟨?_, hcb⟩
      rcases hcY with hcX | hcT
      · by_contra hcZ
        have hcE : c ∉ LinesImplySat.firstBy f n X := fun h => hcZ (Or.inl h)
        obtain ⟨hcard, hall⟩ := LinesImplySat.firstBy_card hX hf hcX hcE
        have hle : (LinesImplySat.firstBy f n X).ncard ≤
            {c | c ∈ LinesImplySat.firstBy f n X ∪ T ∧ f c < f b}.ncard :=
          Set.ncard_le_ncard (fun e he => ⟨Or.inl he, lt_trans (hall e he) hcb⟩)
            ((hfinY.subset hsub).subset (fun c hc => hc.1))
        rw [hcard] at hle
        exact absurd hrZ (not_lt.mpr hle)
      · exact Or.inr hcT
    · exact (hfinY.subset hsub).subset (fun c hc => hc.1)
  · rintro ⟨hbY, hrY⟩
    have hs1 : {c | c ∈ LinesImplySat.firstBy f n X ∪ T ∧ f c < f b} ⊆
        {c | c ∈ X ∪ T ∧ f c < f b} := fun c hc => ⟨hsub hc.1, hc.2⟩
    have hs2 : {c | c ∈ X ∧ f c < f b} ⊆ {c | c ∈ X ∪ T ∧ f c < f b} :=
      fun c hc => ⟨Or.inl hc.1, hc.2⟩
    have hfin : {c | c ∈ X ∪ T ∧ f c < f b}.Finite := hfinY.subset (fun c hc => hc.1)
    refine ⟨?_, lt_of_le_of_lt (Set.ncard_le_ncard hs1 hfin) hrY⟩
    rcases hbY with hbX | hbT
    · exact Or.inl ⟨hbX, lt_of_le_of_lt (Set.ncard_le_ncard hs2 hfin) hrY⟩
    · exact Or.inr hbT

/-- The extremal elements of the extremal elements of `X` together with `T` are the extremal
elements of `X` together with `T`. -/
theorem LinesImplySat.extremal_union (x : V → ℚ) (n : ℕ) (η : Extreme) {X T : Set V}
    (hX : X.Finite) (hT : T.Finite) (hx : Set.InjOn x X) :
    extremal (LinesImplySat.byX x) n η (extremal (LinesImplySat.byX x) n η X ∪ T) =
      extremal (LinesImplySat.byX x) n η (X ∪ T) := by
  cases η
  · simp only [LinesImplySat.extremal_min]
    exact LinesImplySat.firstBy_union hX hT hx
  · simp only [LinesImplySat.extremal_max]
    exact LinesImplySat.firstBy_union hX hT (fun a ha b hb h => hx ha hb (neg_inj.mp h))

/-- Finitely many distinguished elements come up to a line. -/
theorem LinesImplySat.low_finite {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (L : ℕ → Line ν κ V) (i : ℕ) (α : Set (Atom ν κ)) :
    (LinesImplySat.Low χ χs L i α).Finite :=
  ((Set.finite_Iic i).image (fun j => (L j).a)).subset (by
    rintro b ⟨j, hj, rfl, -⟩
    exact ⟨j, hj, rfl⟩)

/-- Finitely many distinguished elements come after a line. -/
theorem LinesImplySat.high_finite {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) (i : ℕ) (α : Set (Atom ν κ)) :
    (LinesImplySat.High χ χs k L i α).Finite :=
  ((Set.finite_Iio k).image (fun j => (L j).a)).subset (by
    rintro b ⟨j, -, hj, rfl, -⟩
    exact ⟨j, hj, rfl⟩)

/-- `𝐱` is injective on the distinguished elements up to a line. -/
theorem LinesImplySat.low_inj {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) {k : ℕ}
    (L : ℕ → Line ν κ V) {i : ℕ} (hi : i < k) {x : V → ℚ}
    (hxa : ∀ j l, j < k → l < k → x (L j).a = x (L l).a → j = l) (α : Set (Atom ν κ)) :
    Set.InjOn x (LinesImplySat.Low χ χs L i α) := by
  rintro b ⟨j, hj, rfl, -⟩ c ⟨l, hl, rfl, -⟩ h
  rw [hxa j l (lt_of_le_of_lt hj hi) (lt_of_le_of_lt hl hi) h]

/-- `𝐱` is injective on the distinguished elements after a line. -/
theorem LinesImplySat.high_inj {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) {k : ℕ}
    (L : ℕ → Line ν κ V) (i : ℕ) {x : V → ℚ}
    (hxa : ∀ j l, j < k → l < k → x (L j).a = x (L l).a → j = l) (α : Set (Atom ν κ)) :
    Set.InjOn x (LinesImplySat.High χ χs k L i α) := by
  rintro b ⟨j, -, hj, rfl, -⟩ c ⟨l, -, hl, rfl, -⟩ h
  rw [hxa j l hj hl h]

/-- Consecutive lines give the same `1`-type to a common element. -/
theorem LinesImplySat.tp1_glue {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    (hφ : IsNormalForm O χ χs) {ℓ ℓ' : Line ν κ V} (hG : Glue χ χs ℓ ℓ') {b : V}
    (hb : b ∈ ℓ.dom ∩ ℓ'.dom) :
    tp1 O (scott χ χs) ℓ.str b = tp1 O (scott χ χs) ℓ'.str b :=
  LinesImplySat.tp1_eq_of_tp2_eq
    (LinesImplySat.tp2_eq_of_sameOn hφ.2.2.2.1 hG.G2_same hb hb)

/-- The claim on extremal elements for the lower side of the first line.

Paper: "This holds for $\domB_1^{\downarrow,\eta}(\alpha)$
and~$\domB_k^{\uparrow,\eta}(\alpha)$ by~\ref{cond:extremal}, as
$\domP_1^{\downarrow} = \set{\ela_1}$ and $\domP_k^{\uparrow} = \emptyset$" (the first of the
two sets).
Paper uses: none -/
theorem LinesImplySat.step10 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (L : ℕ → Line ν κ V) (hℓ : IsProcessingLine χ χs (L 0)) (hinit : Initial (L 0))
    (x : V → ℚ)
    (hx : ∀ b ∈ (L 0).dom, ∀ c ∈ (L 0).dom, ((L 0).str.ord (.le 1) b c ↔ x b ≤ x c)) :
    ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
      (L 0).ofType (scott χ χs) α ((L 0).B .below η) =
        extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.Low χ χs L 0 α) := by
  intro α hα η
  have hL2 := hℓ.L2 α hα .below η
  have hX : (L 0).ofType (scott χ χs) α ((L 0).side .below) =
      LinesImplySat.Low χ χs L 0 α := by
    ext b
    simp only [Line.ofType, Line.side, LinesImplySat.Low, Set.mem_ofPred_eq]
    rw [show (L 0).below = {(L 0).a} from hinit]
    constructor
    · rintro ⟨hb, ht⟩
      rw [Set.mem_singleton_iff] at hb
      subst hb
      exact ⟨0, le_rfl, rfl, ht⟩
    · rintro ⟨j, hj, rfl, ht⟩
      obtain rfl := Nat.le_zero.mp hj
      exact ⟨rfl, ht⟩
  rw [hL2, hX]
  refine LinesImplySat.extremal_congr (P := (L 0).dom) ?_ hx (m + 1) η
  rintro b ⟨j, hj, rfl, -⟩
  obtain rfl := Nat.le_zero.mp hj
  exact hℓ.a_mem

/-- The claim on extremal elements for the upper side of the last line.

Paper: "This holds for $\domB_1^{\downarrow,\eta}(\alpha)$
and~$\domB_k^{\uparrow,\eta}(\alpha)$ by~\ref{cond:extremal}, as
$\domP_1^{\downarrow} = \set{\ela_1}$ and $\domP_k^{\uparrow} = \emptyset$" (the second of the
two sets).
Paper uses: none -/
theorem LinesImplySat.step11 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) (hℓ : IsProcessingLine χ χs (L (k - 1)))
    (hfinal : Final (L (k - 1))) (x : V → ℚ) :
    ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
      (L (k - 1)).ofType (scott χ χs) α ((L (k - 1)).B .above η) =
        extremal (LinesImplySat.byX x) (m + 1) η
          (LinesImplySat.High χ χs k L (k - 1) α) := by
  intro α hα η
  have hL2 := hℓ.L2 α hα .above η
  have hX : (L (k - 1)).ofType (scott χ χs) α ((L (k - 1)).side .above) = ∅ := by
    ext b
    simp only [Line.ofType, Line.side, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [show (L (k - 1)).above = ∅ from hfinal]
    rintro ⟨hb, -⟩
    exact Set.notMem_empty b hb
  have hH : LinesImplySat.High χ χs k L (k - 1) α = ∅ := by
    ext b
    simp only [LinesImplySat.High, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, h1, h2, -⟩
    omega
  have h0 : ∀ le : V → V → Prop, extremal le (m + 1) η ∅ = ∅ := fun le =>
    Set.eq_empty_of_subset_empty (LineFacts.extremal_subset le _ η ∅)
  rw [hL2, hX, hH]
  exact (h0 _).trans (h0 _).symm

/-- By (G4), the lower extremal set of `λᵢ₊₁` consists of the extremal elements, in `λᵢ` and
hence in `𝐱`, of the lower extremal set of `λᵢ` together with `T_{i,α}`.

Paper: "For instance, $\domB_{i+1}^{\downarrow,\min}(\alpha)$ consists of the $m{+}1$ leftmost
elements of $\domB_i^{\downarrow,\min}(\alpha) \cup \rmT_{i,\alpha} \subseteq \domP_i$
in~$\lambda_i$, \ie in~$\bx$,"
Paper uses: none -/
theorem LinesImplySat.step12 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (L : ℕ → Line ν κ V) (i : ℕ) (hℓ : IsProcessingLine χ χs (L i))
    (hG : Glue χ χs (L i) (L (i + 1))) (x : V → ℚ)
    (hx : ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom, ((L i).str.ord (.le 1) b c ↔ x b ≤ x c))
    (α : Set (Atom ν κ)) (hα : α ∈ oneTypes O (scott χ χs)) (η : Extreme) :
    (L (i + 1)).ofType (scott χ χs) α ((L (i + 1)).B .below η) =
      extremal (LinesImplySat.byX x) (m + 1) η
        ((L i).ofType (scott χ χs) α ((L i).B .below η) ∪
          crossing (scott χ χs) (L i) (L (i + 1)) α) := by
  rw [hG.G4_below α hα η]
  refine LinesImplySat.extremal_congr (P := (L i).dom) ?_ hx (m + 1) η
  rintro b (hb | hb)
  · exact hℓ.B_sub .below η hb.1
  · rw [show b = (L (i + 1)).a from hb.1]
    exact hG.G1_mem.2.1

/-- If the lower extremal set of `λᵢ` consists of the extremal elements of `1`-type `α` among
`a₁, …, aᵢ`, then the extremal elements of this set together with `T_{i,α}` are the extremal
elements of `1`-type `α` among `a₁, …, aᵢ₊₁`.

Paper: "and hence of the $m{+}1$ leftmost elements of $1$-type~$\alpha$ among
$\ela_1, \ldots, \ela_{i+1}$."
Paper uses: none -/
theorem LinesImplySat.step13 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (k : ℕ) (L : ℕ → Line ν κ V) (i : ℕ) (hi : i + 1 < k)
    (hG : Glue χ χs (L i) (L (i + 1))) (x : V → ℚ)
    (hxa : ∀ j l, j < k → l < k → x (L j).a = x (L l).a → j = l)
    (α : Set (Atom ν κ)) (η : Extreme)
    (ih : (L i).ofType (scott χ χs) α ((L i).B .below η) =
      extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.Low χ χs L i α)) :
    extremal (LinesImplySat.byX x) (m + 1) η
        ((L i).ofType (scott χ χs) α ((L i).B .below η) ∪
          crossing (scott χ χs) (L i) (L (i + 1)) α) =
      extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.Low χ χs L (i + 1) α) := by
  have htp := LinesImplySat.tp1_glue hφ hG hG.G1_mem.2
  have hcross : LinesImplySat.Low χ χs L i α ∪ crossing (scott χ χs) (L i) (L (i + 1)) α =
      LinesImplySat.Low χ χs L (i + 1) α := by
    ext b
    simp only [Set.mem_union, LinesImplySat.Low, crossing, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨j, hj, hb, ht⟩ | ⟨hb, ht⟩)
      · exact ⟨j, Nat.le_succ_of_le hj, hb, ht⟩
      · exact ⟨i + 1, le_rfl, hb, htp.symm.trans ht⟩
    · rintro ⟨j, hj, hb, ht⟩
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact Or.inl ⟨j, Nat.le_of_lt_succ h, hb, ht⟩
      · subst h
        exact Or.inr ⟨hb, htp.trans ht⟩
  rw [ih, LinesImplySat.extremal_union x (m + 1) η (LinesImplySat.low_finite χ χs L i α)
    ((Set.finite_singleton (L (i + 1)).a).subset (fun b hb => hb.1))
    (LinesImplySat.low_inj χ χs L (Nat.lt_of_succ_lt hi) hxa α), hcross]

/-- The claim on extremal elements for the upper side passes from `λᵢ₊₁` down to `λᵢ`.

Paper: "and propagates by induction, upwards for~$\downarrow$ and downwards for~$\uparrow$,
using~\ref{cond:update}" (the step downwards for~$\uparrow$).
Paper uses: none -/
theorem LinesImplySat.step14 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (k : ℕ) (L : ℕ → Line ν κ V) (i : ℕ) (hi : i + 1 < k)
    (hℓ' : IsProcessingLine χ χs (L (i + 1))) (hG : Glue χ χs (L i) (L (i + 1))) (x : V → ℚ)
    (hx : ∀ b ∈ (L (i + 1)).dom, ∀ c ∈ (L (i + 1)).dom,
      ((L (i + 1)).str.ord (.le 1) b c ↔ x b ≤ x c))
    (hxa : ∀ j l, j < k → l < k → x (L j).a = x (L l).a → j = l)
    (α : Set (Atom ν κ)) (hα : α ∈ oneTypes O (scott χ χs)) (η : Extreme)
    (ih : (L (i + 1)).ofType (scott χ χs) α ((L (i + 1)).B .above η) =
      extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.High χ χs k L (i + 1) α)) :
    (L i).ofType (scott χ χs) α ((L i).B .above η) =
      extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.High χ χs k L i α) := by
  have htp := LinesImplySat.tp1_glue hφ hG hG.G1_mem.2
  have hcross : LinesImplySat.High χ χs k L (i + 1) α ∪
      crossing (scott χ χs) (L i) (L (i + 1)) α = LinesImplySat.High χ χs k L i α := by
    ext b
    simp only [Set.mem_union, LinesImplySat.High, crossing, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨j, hj, hjk, hb, ht⟩ | ⟨hb, ht⟩)
      · exact ⟨j, Nat.lt_of_succ_lt hj, hjk, hb, ht⟩
      · exact ⟨i + 1, Nat.lt_succ_self i, hi, hb, htp.symm.trans ht⟩
    · rintro ⟨j, hj, hjk, hb, ht⟩
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
      · subst h
        exact Or.inr ⟨hb, htp.trans ht⟩
      · exact Or.inl ⟨j, h, hjk, hb, ht⟩
  have hsub : (L (i + 1)).ofType (scott χ χs) α ((L (i + 1)).B .above η) ∪
      crossing (scott χ χs) (L i) (L (i + 1)) α ⊆ (L (i + 1)).dom := by
    rintro b (hb | hb)
    · exact hℓ'.B_sub .above η hb.1
    · rw [show b = (L (i + 1)).a from hb.1]
      exact hG.G1_mem.2.2
  rw [hG.G4_above α hα η]
  refine (LinesImplySat.extremal_congr hsub hx (m + 1) η).trans ?_
  rw [ih, LinesImplySat.extremal_union x (m + 1) η (LinesImplySat.high_finite χ χs k L (i + 1) α)
    ((Set.finite_singleton (L (i + 1)).a).subset (fun b hb => hb.1))
    (LinesImplySat.high_inj χ χs L (i + 1) hxa α), hcross]

/-- Any two lines give the same `2`-type to a pair of their common elements.

Paper: "By~\ref{cond:agreement}, this is well defined, as all lines in the intersection of the
elements' intervals of occurrence agree on it."
Paper uses: none -/
theorem LinesImplySat.step15 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (k : ℕ) (L : ℕ → Line ν κ V)
    (hR : LinesImplySat.Rules χ χs k L) (hI : LinesImplySat.OneInterval k L) :
    ∀ i j, i < k → j < k → ∀ b ∈ (L i).dom ∩ (L j).dom, ∀ c ∈ (L i).dom ∩ (L j).dom,
      tp2 O (scott χ χs) (L i).str b c = tp2 O (scott χ χs) (L j).str b c := by
  intro i j hi hj b hb c hc
  exact LinesImplySat.tp2_eq_of_sameOn hφ.2.2.2.1 (LinesImplySat.sameOn_any hR hI i j hi hj)
    hb hc

/-- If `aⱼ`, of `1`-type `α`, comes after the line `λ_r` and does not occur in it, then both
upper extremal sets of `λ_r` for `α` have `m + 1` elements, those of the `min`-set to the left
and those of the `max`-set to the right of `aⱼ` in `𝐱`.

Paper: "By the claim on extremal elements, $\domB_{i+1}^{\uparrow,\min}(\alpha)$ and
$\domB_{i+1}^{\uparrow,\max}(\alpha)$ consist of $m{+}1$ elements each, all to the left and all
to the right of~$\ela_j$, respectively."
Paper uses: none -/
theorem LinesImplySat.step16 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (k : ℕ)
    (L : ℕ → Line ν κ V) (r j : ℕ) (hrj : r < j) (hjk : j < k)
    (hℓ : IsProcessingLine χ χs (L r)) (x : V → ℚ)
    (hxa : ∀ j l, j < k → l < k → x (L j).a = x (L l).a → j = l)
    (hnot : (L j).a ∉ (L r).dom) (α : Set (Atom ν κ))
    (hαj : tp1 O (scott χ χs) (L j).str (L j).a = α)
    (hext : ∀ η, (L r).ofType (scott χ χs) α ((L r).B .above η) =
      extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.High χ χs k L r α)) :
    ((L r).ofType (scott χ χs) α ((L r).B .above .min)).ncard = m + 1 ∧
      (∀ b ∈ (L r).ofType (scott χ χs) α ((L r).B .above .min), x b < x (L j).a) ∧
      ((L r).ofType (scott χ χs) α ((L r).B .above .max)).ncard = m + 1 ∧
      (∀ b ∈ (L r).ofType (scott χ χs) α ((L r).B .above .max), x (L j).a < x b) := by
  have hmemH : (L j).a ∈ LinesImplySat.High χ χs k L r α := ⟨j, hrj, hjk, rfl, hαj⟩
  have hnotE : ∀ η, (L j).a ∉
      extremal (LinesImplySat.byX x) (m + 1) η (LinesImplySat.High χ χs k L r α) :=
    fun η h => by
      rw [← hext η] at h
      exact hnot (hℓ.B_sub .above η h.1)
  have hfin := LinesImplySat.high_finite χ χs k L r α
  have hinj := LinesImplySat.high_inj χ χs L r hxa α
  have hmin := LinesImplySat.firstBy_card hfin hinj hmemH (by
    rw [← LinesImplySat.extremal_min]; exact hnotE .min)
  have hmax := LinesImplySat.firstBy_card (f := fun v => -x v) hfin
    (fun a ha b hb h => hinj ha hb (neg_inj.mp h)) hmemH (by
    rw [← LinesImplySat.extremal_max]; exact hnotE .max)
  rw [hext .min, hext .max, LinesImplySat.extremal_min, LinesImplySat.extremal_max]
  exact ⟨hmin.1, hmin.2, hmax.1, fun b hb => neg_lt_neg_iff.mp (hmax.2 b hb)⟩

/-- For consecutive lines `λᵢ` and `λᵢ₊₁`, an element `b` of an upper extremal set of `λᵢ₊₁`
satisfies `aᵢ ≺₂ aᵢ₊₁ ≺₂ b` in `λᵢ₊₁`.

Paper: "and $\ela_i \less_2 \ela_{i+1} \less_2 \elb$ holds in~$\lambda_{i+1}$,"
Paper uses: none -/
theorem LinesImplySat.step17 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    {ℓ ℓ' : Line ν κ V} (hℓ' : IsProcessingLine χ χs ℓ') (hG : Glue χ χs ℓ ℓ')
    (α : Set (Atom ν κ)) (hα : α ∈ oneTypes O (scott χ χs)) (η : Extreme) (b : V)
    (hb : b ∈ ℓ'.ofType (scott χ χs) α (ℓ'.B .above η)) :
    strict (ℓ'.str.ord (.le 2)) ℓ.a ℓ'.a ∧ strict (ℓ'.str.ord (.le 2)) ℓ'.a b := by
  rw [hℓ'.L2 α hα .above η] at hb
  have hb' : b ∈ ℓ'.ofType (scott χ χs) α (ℓ'.side .above) :=
    LineFacts.extremal_subset _ _ η _ hb
  exact ⟨(hℓ'.L1_succ ℓ.a hG.G1_mem.1.2 ℓ'.a hℓ'.a_mem hG.G1_succ.2).1, hb'.1.2⟩

/-- A unary atom in `x` of a predicate of `φ` is an atom in `x` over the signature. -/
theorem LinesImplySat.rel_x_mem {φ : Formula ν κ} {P : ν} (hP : (P, 1) ∈ φ.preds) :
    Atom.rel P [Term.var Var.x] ∈ sigAtoms O φ {Var.x} := by
  refine ⟨hP, ?_, ?_⟩
  · rintro c ⟨t, ht, hc⟩
    simp only [Atom.terms, List.mem_singleton] at ht
    subst ht
    exact absurd hc (Set.notMem_empty c)
  · rintro v ⟨t, ht, hv⟩
    simp only [Atom.terms, List.mem_singleton] at ht
    subst ht
    exact hv

/-- A binary atom in `x, x` of a predicate of `φ` is an atom in `x` over the signature. -/
theorem LinesImplySat.rel_xx_mem {φ : Formula ν κ} {P : ν} (hP : (P, 2) ∈ φ.preds) :
    Atom.rel P [Term.var Var.x, Term.var Var.x] ∈ sigAtoms O φ {Var.x} := by
  refine ⟨hP, ?_, ?_⟩
  · rintro c ⟨t, ht, hc⟩
    simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    subst ht
    exact absurd hc (Set.notMem_empty c)
  · rintro v ⟨t, ht, hv⟩
    simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    subst ht
    exact hv

/-- Two pairs, of two structures, that match on equality, on the distinguished symbols and on
the unary and binary predicates of `φ` give the same truth values to the atoms over the
signature of `φ`, in both orders of the pairs. -/
theorem LinesImplySat.holds_pair {A B : Type} {φ : Formula ν κ} (hφc : φ.consts = ∅)
    (hUB : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2) (𝔄 : Struct ν κ A) (𝔅 : Struct ν κ B) (a b : A)
    (a' b' : B) (hE : a = b ↔ a' = b')
    (hO : ∀ o ∈ O, (𝔄.ord o a a ↔ 𝔅.ord o a' a') ∧ (𝔄.ord o a b ↔ 𝔅.ord o a' b') ∧
      (𝔄.ord o b a ↔ 𝔅.ord o b' a') ∧ (𝔄.ord o b b ↔ 𝔅.ord o b' b'))
    (hR1 : ∀ P, (P, 1) ∈ φ.preds → (𝔄.rel P [a] ↔ 𝔅.rel P [a']) ∧ (𝔄.rel P [b] ↔ 𝔅.rel P [b']))
    (hR2 : ∀ P, (P, 2) ∈ φ.preds → (𝔄.rel P [a, a] ↔ 𝔅.rel P [a', a']) ∧
      (𝔄.rel P [a, b] ↔ 𝔅.rel P [a', b']) ∧ (𝔄.rel P [b, a] ↔ 𝔅.rel P [b', a']) ∧
      (𝔄.rel P [b, b] ↔ 𝔅.rel P [b', b'])) :
    ∀ α ∈ sigAtoms O φ Set.univ, 𝔄.HoldsAtom (asg a b) α ↔ 𝔅.HoldsAtom (asg a' b') α := by
  intro α hα
  refine LinesImplySat.holdsAtom_iff hφc 𝔄 𝔅 (asg a b) (asg a' b') ?_ ?_ ?_ α hα
  · intro v w
    cases v <;> cases w
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact hE
    · exact ⟨fun h => (hE.mp h.symm).symm, fun h => (hE.mpr h.symm).symm⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro o ho v w
    cases v <;> cases w
    · exact (hO o ho).1
    · exact (hO o ho).2.1
    · exact (hO o ho).2.2.1
    · exact (hO o ho).2.2.2
  · rintro ⟨P, n⟩ hp vs hlen
    rcases hUB _ hp with h | h
    · have h' : n = 1 := h
      subst h'
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
      cases v
      · exact (hR1 P hp).1
      · exact (hR1 P hp).2
    · have h' : n = 2 := h
      subst h'
      obtain ⟨v, w, rfl⟩ := List.length_eq_two.mp hlen
      cases v <;> cases w
      · exact (hR2 P hp).1
      · exact (hR2 P hp).2.1
      · exact (hR2 P hp).2.2.1
      · exact (hR2 P hp).2.2.2

/-- The order `⪯₁` of the glued structure compares the values of `𝐱`. -/
theorem LinesImplySat.model_ord_le1 (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (i j : Fin k) :
    (LinesImplySat.model k hk L x pick).ord (.le 1) i j ↔ x (L i).a ≤ x (L j).a := by
  simp [LinesImplySat.model]

/-- The order `⪯₂` of the glued structure is the order of the indices. -/
theorem LinesImplySat.model_ord_le2 (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (i j : Fin k) :
    (LinesImplySat.model k hk L x pick).ord (.le 2) i j ↔ i ≤ j := by
  simp [LinesImplySat.model]

/-- The relation `S₂` of the glued structure relates an index to the next one. -/
theorem LinesImplySat.model_ord_succ2 (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (i j : Fin k) :
    (LinesImplySat.model k hk L x pick).ord (.succ 2) i j ↔ (i : ℕ) + 1 = j := by
  simp [LinesImplySat.model]

/-- A predicate holds of the pair `aᵢ, aᵢ` in the glued structure as it does in `λᵢ`. -/
theorem LinesImplySat.model_rel_diag (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (P : ν) (i : Fin k) :
    (LinesImplySat.model k hk L x pick).rel P [i, i] ↔
      (L i).str.rel P [(L i).a, (L i).a] := by
  simp [LinesImplySat.model]

/-- For `i < j`, a predicate holds of the pair `aᵢ, aⱼ` in the glued structure as it does of
`aᵢ` and the element that stands for `aⱼ` in the line of the pair. -/
theorem LinesImplySat.model_rel_lt (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (P : ν) {i j : Fin k} (h : i < j) :
    (LinesImplySat.model k hk L x pick).rel P [i, j] ↔
      (L (LinesImplySat.pairLine k L i j)).str.rel P
        [(L i).a, LinesImplySat.pairSnd k L pick i j] := by
  simp [LinesImplySat.model, ne_of_lt h, h]

/-- For `i < j`, a predicate holds of the pair `aⱼ, aᵢ` in the glued structure as it does of
the element that stands for `aⱼ` and `aᵢ` in the line of the pair. -/
theorem LinesImplySat.model_rel_gt (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (P : ν) {i j : Fin k} (h : i < j) :
    (LinesImplySat.model k hk L x pick).rel P [j, i] ↔
      (L (LinesImplySat.pairLine k L i j)).str.rel P
        [LinesImplySat.pairSnd k L pick i j, (L i).a] := by
  simp [LinesImplySat.model, ne_of_gt h, not_lt_of_gt h]

/-- The line of a pair that occurs together in a line is a line that contains both elements. -/
theorem LinesImplySat.pairLine_together {k : ℕ} {L : ℕ → Line ν κ V} {i j : ℕ}
    (h : LinesImplySat.Together k L i j) :
    LinesImplySat.pairLine k L i j < k ∧
      (L i).a ∈ (L (LinesImplySat.pairLine k L i j)).dom ∧
      (L j).a ∈ (L (LinesImplySat.pairLine k L i j)).dom := by
  have h' : LinesImplySat.pairLine k L i j = Classical.choose h := by
    simp [LinesImplySat.pairLine, h]
  rw [h']
  exact Classical.choose_spec h

/-- The line of a pair `aᵢ, aⱼ` that never occurs together is `λᵢ₊₁`. -/
theorem LinesImplySat.pairLine_not {k : ℕ} {L : ℕ → Line ν κ V} {i j : ℕ}
    (h : ¬ LinesImplySat.Together k L i j) : LinesImplySat.pairLine k L i j = i + 1 := by
  simp [LinesImplySat.pairLine, h]

/-- For a pair `aᵢ, aⱼ` that occurs together in a line, `aⱼ` stands for itself. -/
theorem LinesImplySat.pairSnd_together {k : ℕ} {L : ℕ → Line ν κ V} (pick : ℕ → ℕ → V)
    {i j : ℕ} (h : LinesImplySat.Together k L i j) :
    LinesImplySat.pairSnd k L pick i j = (L j).a := by
  simp [LinesImplySat.pairSnd, h]

/-- For a pair `aᵢ, aⱼ` that never occurs together, the picked element stands for `aⱼ`. -/
theorem LinesImplySat.pairSnd_not {k : ℕ} {L : ℕ → Line ν κ V} (pick : ℕ → ℕ → V) {i j : ℕ}
    (h : ¬ LinesImplySat.Together k L i j) :
    LinesImplySat.pairSnd k L pick i j = pick i j := by
  simp [LinesImplySat.pairSnd, h]

/-- Not in the paper: the glued structure is ordered. This is immediate from its definition:
`⪯₂` is the order of the indices with successor relation `S₂`, and `⪯₁` compares the values of
the injection `𝐱`.

Paper uses: none -/
theorem LinesImplySat.model_ordered (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ)
    (pick : ℕ → ℕ → V) (hxa : ∀ i j, i < k → j < k → x (L i).a = x (L j).a → i = j) :
    Ordered O (LinesImplySat.model k hk L x pick) := by
  have h1 := LinesImplySat.model_ord_le1 k hk L x pick
  have h2 := LinesImplySat.model_ord_le2 k hk L x pick
  have h3 := LinesImplySat.model_ord_succ2 k hk L x pick
  have hlin1 : IsLinOrd ((LinesImplySat.model k hk L x pick).ord (.le 1)) := by
    refine ⟨fun a => (h1 a a).mpr le_rfl, fun a b hab hba => ?_,
      fun a b c hab hbc => (h1 a c).mpr (le_trans ((h1 a b).mp hab) ((h1 b c).mp hbc)),
      fun a b => ?_⟩
    · exact Fin.ext (hxa a b a.isLt b.isLt
        (le_antisymm ((h1 a b).mp hab) ((h1 b a).mp hba)))
    · rcases le_total (x (L a).a) (x (L b).a) with h | h
      · exact Or.inl ((h1 a b).mpr h)
      · exact Or.inr ((h1 b a).mpr h)
  have hlin2 : IsLinOrd ((LinesImplySat.model k hk L x pick).ord (.le 2)) := by
    refine ⟨fun a => (h2 a a).mpr le_rfl,
      fun a b hab hba => le_antisymm ((h2 a b).mp hab) ((h2 b a).mp hba),
      fun a b c hab hbc => (h2 a c).mpr (le_trans ((h2 a b).mp hab) ((h2 b c).mp hbc)),
      fun a b => ?_⟩
    rcases le_total a b with h | h
    · exact Or.inl ((h2 a b).mpr h)
    · exact Or.inr ((h2 b a).mpr h)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i = 1 ∨ i = 2 := by simpa [O] using hi
    rcases hi' with rfl | rfl
    · exact hlin1
    · exact hlin2
  · have hi' : i = 2 := by simpa [O] using hi
    subst hi'
    refine ⟨_, hlin2, ?_, fun _ => rfl⟩
    funext a b
    apply propext
    rw [h3]
    simp only [succOf, strict, h2]
    have ha := a.isLt
    have hb := b.isLt
    constructor
    · intro h
      refine ⟨⟨Fin.le_def.mpr (by omega), fun hba => ?_⟩, ?_⟩
      · have := Fin.le_def.mp hba
        omega
      · rintro ⟨c, ⟨-, hca⟩, hcb, hbc⟩
        omega
    · rintro ⟨⟨-, hba⟩, hno⟩
      by_contra hne
      have hc : (a : ℕ) + 1 < k := by omega
      refine hno ⟨⟨a + 1, hc⟩, ⟨Fin.le_def.mpr (Nat.le_succ a), fun h' => ?_⟩,
        Fin.le_def.mpr ?_, fun h' => ?_⟩
      · have := Fin.le_def.mp h'
        simp at this
      · show (a : ℕ) + 1 ≤ b
        omega
      · have h8 : (b : ℕ) ≤ a + 1 := Fin.le_def.mp h'
        omega

/-- In the glued structure, the element `aᵢ` matches every element of a line that has the
`1`-type of `aᵢ` in `λᵢ`: on the distinguished symbols and on the predicates of `φ`. -/
theorem LinesImplySat.model_diag {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} (k : ℕ)
    (hk : 0 < k) (L : ℕ → Line ν κ V) (x : V → ℚ) (pick : ℕ → ℕ → V) {r : ℕ}
    (hℓ : IsProcessingLine χ χs (L r)) (i : Fin k) {u : V} (hu : u ∈ (L r).dom)
    (htp : tp1 O (scott χ χs) (L r).str u = tp1 O (scott χ χs) (L i).str (L i).a) :
    (∀ o ∈ O, (LinesImplySat.model k hk L x pick).ord o i i ↔ (L r).str.ord o u u) ∧
    (∀ P, (P, 1) ∈ (scott χ χs).preds →
      ((LinesImplySat.model k hk L x pick).rel P [i] ↔ (L r).str.rel P [u])) ∧
    (∀ P, (P, 2) ∈ (scott χ χs).preds →
      ((LinesImplySat.model k hk L x pick).rel P [i, i] ↔ (L r).str.rel P [u, u])) := by
  have hat := LinesImplySat.atoms_of_tp1_eq htp
  refine ⟨fun o ho => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · rcases ho with rfl | rfl | rfl
    · exact ⟨fun _ => hℓ.L1_le₁.refl u hu,
        fun _ => (LinesImplySat.model_ord_le1 k hk L x pick i i).mpr le_rfl⟩
    · exact ⟨fun _ => hℓ.L1_le₂.refl u hu,
        fun _ => (LinesImplySat.model_ord_le2 k hk L x pick i i).mpr le_rfl⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (LinesImplySat.model_ord_succ2 k hk L x pick i i).mp h
        omega
      · have h' := (hℓ.L1_succ u hu u hu h).1
        exact absurd h'.1 h'.2
  · exact (hat _ (LinesImplySat.rel_x_mem hP)).symm
  · exact (LinesImplySat.model_rel_diag k hk L x pick P i).trans
      (hat _ (LinesImplySat.rel_xx_mem hP)).symm

/-- In the glued structure, a pair `aᵢ, aⱼ` with `i < j` has the atoms of a pair `u, v` of a
line, in both orders, and `χ` holds at that pair of the line in both orders. If `aᵢ` and `aⱼ`
occur together in a line, then `u, v` are `aᵢ, aⱼ` themselves. -/
theorem LinesImplySat.model_pair {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V)
    (hR : LinesImplySat.Rules χ χs k L)
    (hord2 : ∀ i j l, i < k → j < l → l < k → (L j).a ∈ (L i).dom → (L l).a ∈ (L i).dom →
      strict ((L i).str.ord (.le 2)) (L j).a (L l).a ∧
        ((L i).str.ord (.succ 2) (L j).a (L l).a ↔ l = j + 1))
    (x : V → ℚ)
    (hx : ∀ i, i < k → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom,
      ((L i).str.ord (.le 1) b c ↔ x b ≤ x c))
    (hwd : ∀ i j, i < k → j < k → ∀ b ∈ (L i).dom ∩ (L j).dom, ∀ c ∈ (L i).dom ∩ (L j).dom,
      tp2 O (scott χ χs) (L i).str b c = tp2 O (scott χ χs) (L j).str b c)
    (hchi : ∀ i, i < k → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom, (L i).str.Sat (asg b c) χ)
    (pick : ℕ → ℕ → V)
    (hpick : ∀ i j, i < j → j < k → ¬ LinesImplySat.Together k L i j →
      LinesImplySat.Fits χ χs L x i j (pick i j))
    (i j : Fin k) (hij : i < j) :
    ∃ r u v, r < k ∧ u ∈ (L r).dom ∧ v ∈ (L r).dom ∧
      (L r).str.Sat (asg u v) χ ∧ (L r).str.Sat (asg v u) χ ∧
      (∀ α ∈ sigAtoms O (scott χ χs) Set.univ,
        (LinesImplySat.model k hk L x pick).HoldsAtom (asg i j) α ↔
          (L r).str.HoldsAtom (asg u v) α) ∧
      (∀ α ∈ sigAtoms O (scott χ χs) Set.univ,
        (LinesImplySat.model k hk L x pick).HoldsAtom (asg j i) α ↔
          (L r).str.HoldsAtom (asg v u) α) ∧
      (LinesImplySat.Together k L i j → u = (L i).a ∧ v = (L j).a) := by
  have hline := hR.2.1
  have hglue := hR.2.2.2.2
  have hφc := hφ.2.2.2.1
  have hUB := hφ.2.2.2.2
  have hijn : (i : ℕ) < j := hij
  have hne_ij : i ≠ j := ne_of_lt hij
  -- the common part: a pair `u, v` of a line `λ_r` that matches `aᵢ, aⱼ`
  have core : ∀ r u v, r < k → IsProcessingLine χ χs (L r) → u ∈ (L r).dom → v ∈ (L r).dom →
      u ≠ v →
      tp1 O (scott χ χs) (L r).str u = tp1 O (scott χ χs) (L i).str (L i).a →
      tp1 O (scott χ χs) (L r).str v = tp1 O (scott χ χs) (L j).str (L j).a →
      (∀ o ∈ O, ((LinesImplySat.model k hk L x pick).ord o i j ↔ (L r).str.ord o u v) ∧
        ((LinesImplySat.model k hk L x pick).ord o j i ↔ (L r).str.ord o v u)) →
      (∀ P, ((LinesImplySat.model k hk L x pick).rel P [i, j] ↔ (L r).str.rel P [u, v]) ∧
        ((LinesImplySat.model k hk L x pick).rel P [j, i] ↔ (L r).str.rel P [v, u])) →
      (∀ α ∈ sigAtoms O (scott χ χs) Set.univ,
        (LinesImplySat.model k hk L x pick).HoldsAtom (asg i j) α ↔
          (L r).str.HoldsAtom (asg u v) α) ∧
      (∀ α ∈ sigAtoms O (scott χ χs) Set.univ,
        (LinesImplySat.model k hk L x pick).HoldsAtom (asg j i) α ↔
          (L r).str.HoldsAtom (asg v u) α) := by
    intro r u v _ hℓ hu hv huv htu htv hO hRel
    have hDi := LinesImplySat.model_diag k hk L x pick hℓ i hu htu
    have hDj := LinesImplySat.model_diag k hk L x pick hℓ j hv htv
    refine ⟨LinesImplySat.holds_pair hφc hUB _ _ i j u v
        ⟨fun h => absurd h hne_ij, fun h => absurd h huv⟩
        (fun o ho => ⟨hDi.1 o ho, (hO o ho).1, (hO o ho).2, hDj.1 o ho⟩)
        (fun P hP => ⟨hDi.2.1 P hP, hDj.2.1 P hP⟩)
        (fun P hP => ⟨hDi.2.2 P hP, (hRel P).1, (hRel P).2, hDj.2.2 P hP⟩),
      LinesImplySat.holds_pair hφc hUB _ _ j i v u
        ⟨fun h => absurd h.symm hne_ij, fun h => absurd h.symm huv⟩
        (fun o ho => ⟨hDj.1 o ho, (hO o ho).2, (hO o ho).1, hDi.1 o ho⟩)
        (fun P hP => ⟨hDj.2.1 P hP, hDi.2.1 P hP⟩)
        (fun P hP => ⟨hDj.2.2 P hP, (hRel P).2, (hRel P).1, hDi.2.2 P hP⟩)⟩
  by_cases hT : LinesImplySat.Together k L i j
  · obtain ⟨hr, hui, huj⟩ := LinesImplySat.pairLine_together hT
    have hℓ := hline _ hr
    have ho := hord2 _ i j hr hijn j.isLt hui huj
    have hne : (L i).a ≠ (L j).a := fun h => by
      rw [h] at ho
      exact ho.1.2 ho.1.1
    have hsnd := LinesImplySat.pairSnd_together pick hT
    have hcore := core _ (L i).a (L j).a hr hℓ hui huj hne
      (LinesImplySat.tp1_eq_of_tp2_eq (hwd _ i hr i.isLt _ ⟨hui, (hline i i.isLt).a_mem⟩ _
        ⟨hui, (hline i i.isLt).a_mem⟩))
      (LinesImplySat.tp1_eq_of_tp2_eq (hwd _ j hr j.isLt _ ⟨huj, (hline j j.isLt).a_mem⟩ _
        ⟨huj, (hline j j.isLt).a_mem⟩))
      (by
        intro o ho'
        rcases ho' with rfl | rfl | rfl
        · exact ⟨(LinesImplySat.model_ord_le1 k hk L x pick i j).trans
              (hx _ hr _ hui _ huj).symm,
            (LinesImplySat.model_ord_le1 k hk L x pick j i).trans (hx _ hr _ huj _ hui).symm⟩
        · exact ⟨⟨fun _ => ho.1.1,
              fun _ => (LinesImplySat.model_ord_le2 k hk L x pick i j).mpr (le_of_lt hij)⟩,
            ⟨fun h => absurd ((LinesImplySat.model_ord_le2 k hk L x pick j i).mp h)
                (not_le_of_gt hij),
              fun h => absurd h ho.1.2⟩⟩
        · refine ⟨(LinesImplySat.model_ord_succ2 k hk L x pick i j).trans
              ⟨fun h => ho.2.mpr h.symm, fun h => (ho.2.mp h).symm⟩,
            ⟨fun h => ?_, fun h => absurd ((hℓ.L1_succ _ huj _ hui h).1.1) ho.1.2⟩⟩
          have := (LinesImplySat.model_ord_succ2 k hk L x pick j i).mp h
          omega)
      (by
        intro P
        refine ⟨?_, ?_⟩
        · rw [LinesImplySat.model_rel_lt k hk L x pick P hij, hsnd]
        · rw [LinesImplySat.model_rel_gt k hk L x pick P hij, hsnd])
    exact ⟨_, (L i).a, (L j).a, hr, hui, huj, hchi _ hr _ hui _ huj, hchi _ hr _ huj _ hui,
      hcore.1, hcore.2, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨hbP, htype, hle1, hle1', hstr, hns, hχ1, hχ2⟩ := hpick i j hijn j.isLt hT
    have hi1 : (i : ℕ) + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hijn) j.isLt
    have hG := hglue i hi1
    have hai : (L i).a ∈ (L (i + 1)).dom := hG.G1_mem.1.2
    have hℓ := hline (i + 1) hi1
    have hline_eq := LinesImplySat.pairLine_not hT
    have hsnd := LinesImplySat.pairSnd_not pick hT
    have hj1 : (j : ℕ) ≠ i + 1 := fun h => hT ⟨i + 1, hi1, hai, by rw [h]; exact hℓ.a_mem⟩
    have hne : (L i).a ≠ pick i j := fun h => by
      rw [← h] at hstr
      exact hstr.2 hstr.1
    have hcore := core (i + 1) (L i).a (pick i j) hi1 hℓ hai hbP hne
      (LinesImplySat.tp1_eq_of_tp2_eq (hwd _ i hi1 i.isLt _ ⟨hai, (hline i i.isLt).a_mem⟩ _
        ⟨hai, (hline i i.isLt).a_mem⟩))
      htype
      (by
        intro o ho'
        rcases ho' with rfl | rfl | rfl
        · exact ⟨(LinesImplySat.model_ord_le1 k hk L x pick i j).trans hle1.symm,
            (LinesImplySat.model_ord_le1 k hk L x pick j i).trans hle1'.symm⟩
        · exact ⟨⟨fun _ => hstr.1,
              fun _ => (LinesImplySat.model_ord_le2 k hk L x pick i j).mpr (le_of_lt hij)⟩,
            ⟨fun h => absurd ((LinesImplySat.model_ord_le2 k hk L x pick j i).mp h)
                (not_le_of_gt hij),
              fun h => absurd h hstr.2⟩⟩
        · refine ⟨⟨fun h => absurd ((LinesImplySat.model_ord_succ2 k hk L x pick i j).mp h).symm
                hj1, fun h => absurd h hns⟩,
            ⟨fun h => ?_, fun h => absurd ((hℓ.L1_succ _ hbP _ hai h).1.1) hstr.2⟩⟩
          have := (LinesImplySat.model_ord_succ2 k hk L x pick j i).mp h
          omega)
      (by
        intro P
        refine ⟨?_, ?_⟩
        · rw [LinesImplySat.model_rel_lt k hk L x pick P hij, hline_eq, hsnd]
        · rw [LinesImplySat.model_rel_gt k hk L x pick P hij, hline_eq, hsnd])
    exact ⟨i + 1, (L i).a, pick i j, hi1, hai, hbP, hχ1, hχ2, hcore.1, hcore.2,
      fun h => absurd h hT⟩

/-- The glued structure satisfies `φ`: every pair of its elements has the `2`-type of a pair
of a line, which entails `χ`, and every `aᵢ` has its witnesses of `λᵢ`.

Paper: "This completes~$\strA$, and we have~$\strA \models \varphi$."
Paper uses: none -/
theorem LinesImplySat.step18 {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (k : ℕ) (hk : 0 < k) (L : ℕ → Line ν κ V)
    (hR : LinesImplySat.Rules χ χs k L)
    (hproc : ∀ i, i < k → ∀ b ∈ (L i).dom, ∃ j, j < k ∧ b = (L j).a)
    (hord2 : ∀ i j l, i < k → j < l → l < k → (L j).a ∈ (L i).dom → (L l).a ∈ (L i).dom →
      strict ((L i).str.ord (.le 2)) (L j).a (L l).a ∧
        ((L i).str.ord (.succ 2) (L j).a (L l).a ↔ l = j + 1))
    (x : V → ℚ)
    (hx : ∀ i, i < k → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom,
      ((L i).str.ord (.le 1) b c ↔ x b ≤ x c))
    (hwd : ∀ i j, i < k → j < k → ∀ b ∈ (L i).dom ∩ (L j).dom, ∀ c ∈ (L i).dom ∩ (L j).dom,
      tp2 O (scott χ χs) (L i).str b c = tp2 O (scott χ χs) (L j).str b c)
    (hwit : ∀ i, i < k → ∀ t : Fin m, ∃ w ∈ (L i).wst (L i).a,
      (L i).str.Sat (asg (L i).a w) (χs t))
    (hchi : ∀ i, i < k → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom, (L i).str.Sat (asg b c) χ)
    (pick : ℕ → ℕ → V)
    (hpick : ∀ i j, i < j → j < k → ¬ LinesImplySat.Together k L i j →
      LinesImplySat.Fits χ χs L x i j (pick i j)) :
    (LinesImplySat.model k hk L x pick).Models (scott χ χs) := by
  have hline := hR.2.1
  have hφc := hφ.2.2.2.1
  have hUB := hφ.2.2.2.2
  have hOsub : (scott χ χs).ordSyms ⊆ O := hφ.2.2.1.1.2
  have hpair := LinesImplySat.model_pair χ χs hφ k hk L hR hord2 x hx hwd hchi pick hpick
  have hχsig : ∀ α ∈ χ.atoms, α ∈ sigAtoms O (scott χ χs) Set.univ := fun α hα =>
    FormulaFacts.atom_in_sig hOsub (FormulaFacts.atoms_chi χ χs hα)
  have hχssig : ∀ t, ∀ α ∈ (χs t).atoms, α ∈ sigAtoms O (scott χ χs) Set.univ := fun t α hα =>
    FormulaFacts.atom_in_sig hOsub (FormulaFacts.atoms_chis χ χs t hα)
  -- every pair satisfies the universal conjunct
  have hA : ∀ i j : Fin k, (LinesImplySat.model k hk L x pick).Sat (asg i j) χ := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨r, u, v, -, -, -, hχ1, -, hat, -, -⟩ := hpair i j h
      exact (FormulaFacts.qf_sat_congr _ _ _ _ χ hφ.1
        (fun α hα => hat α (hχsig α hα))).mpr hχ1
    · subst h
      have hℓ := hline i i.isLt
      have hD := LinesImplySat.model_diag k hk L x pick hℓ i hℓ.a_mem rfl
      have hat := LinesImplySat.holds_pair hφc hUB (LinesImplySat.model k hk L x pick)
        (L i).str i i (L i).a (L i).a ⟨fun _ => rfl, fun _ => rfl⟩
        (fun o ho => ⟨hD.1 o ho, hD.1 o ho, hD.1 o ho, hD.1 o ho⟩)
        (fun P hP => ⟨hD.2.1 P hP, hD.2.1 P hP⟩)
        (fun P hP => ⟨hD.2.2 P hP, hD.2.2 P hP, hD.2.2 P hP, hD.2.2 P hP⟩)
      exact (FormulaFacts.qf_sat_congr _ _ _ _ χ hφ.1
        (fun α hα => hat α (hχsig α hα))).mpr (hchi i i.isLt _ hℓ.a_mem _ hℓ.a_mem)
    · obtain ⟨r, u, v, -, -, -, -, hχ2, -, hat, -⟩ := hpair j i h
      exact (FormulaFacts.qf_sat_congr _ _ _ _ χ hφ.1
        (fun α hα => hat α (hχsig α hα))).mpr hχ2
  -- every element has a witness for every existential conjunct
  have hB : ∀ (i : Fin k) (t : Fin m), ∃ j : Fin k, i ≠ j ∧
      (LinesImplySat.model k hk L x pick).Sat (asg i j) (χs t) := by
    intro i t
    have hℓ := hline i i.isLt
    obtain ⟨w, hw, hsat⟩ := hwit i i.isLt t
    have hw' := hℓ.wst_sub _ hℓ.a_mem hw
    obtain ⟨j, hj, rfl⟩ := hproc i i.isLt w hw'.1
    have hne : i ≠ ⟨j, hj⟩ := fun h => hw'.2 (Set.mem_singleton_iff.mpr (by rw [h]))
    have hT : LinesImplySat.Together k L i j := ⟨i, i.isLt, hℓ.a_mem, hw'.1⟩
    refine ⟨⟨j, hj⟩, hne, ?_⟩
    -- the two elements have, in a common line, the atoms that they have in `λᵢ`
    have hlines : ∀ r, r < k → (L i).a ∈ (L r).dom → (L j).a ∈ (L r).dom →
        (L r).str.Sat (asg (L i).a (L j).a) (χs t) := by
      intro r hr h1 h2
      have hat := LinesImplySat.atoms_of_tp2_eq
        (hwd r i hr i.isLt _ ⟨h1, hℓ.a_mem⟩ _ ⟨h2, hw'.1⟩)
      exact (FormulaFacts.qf_sat_congr _ _ _ _ (χs t) (hφ.2.1 t)
        (fun α hα => hat α (hχssig t α hα))).mpr hsat
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨r, u, v, hr, hu, hv, -, -, hat, -, htog⟩ := hpair i ⟨j, hj⟩ h
      obtain ⟨rfl, rfl⟩ := htog hT
      exact (FormulaFacts.qf_sat_congr _ _ _ _ (χs t) (hφ.2.1 t)
        (fun α hα => hat α (hχssig t α hα))).mpr (hlines r hr hu hv)
    · obtain ⟨r, u, v, hr, hu, hv, -, -, -, hat, htog⟩ := hpair ⟨j, hj⟩ i h
      obtain ⟨rfl, rfl⟩ := htog ⟨i, i.isLt, hw'.1, hℓ.a_mem⟩
      exact (FormulaFacts.qf_sat_congr _ _ _ _ (χs t) (hφ.2.1 t)
        (fun α hα => hat α (hχssig t α hα))).mpr (hlines r hr hv hu)
  intro g
  refine (FormulaFacts.sat_scott _ g χ χs).2 ⟨hA, fun t a => ?_⟩
  obtain ⟨b, hne, hb⟩ := hB a t
  exact ⟨b, hne.symm, hb⟩

/--
---
conclusion: Lax238815.LinesImplySat.lines_imply_sat
---
The elements are renamed so that each has a single interval of occurrence. Every distinguished
element is then below the lines from its own line on and above the earlier ones, and every
element of a line is a distinguished element. The model on the distinguished elements takes
`⪯₂` and `S₂` from their indices, `⪯₁` from an injection into `ℚ` built line by line, the
`2`-type of a pair that occurs together in a line from that line, and the `2`-type of any
other pair `aᵢ, aⱼ` from `aᵢ` and an extremal element of `λᵢ₊₁`.
-/
theorem LinesImplySat {ν κ U : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (ls : List (Line ν κ U)) :
    Satisfied χ χs ls → FinSat O (scott χ χs) := by
  intro hls
  -- paper: "We build a model 𝔄 whose elements are the distinguished elements of the lines."
  -- paper: "An interval of occurrence of an element is a maximal interval λᵢ, …, λⱼ of lines
  -- containing it. We rename every element apart in each of its intervals of occurrence. That
  -- is to say, for each element b and each interval of occurrence λᵢ, …, λⱼ, we replace b
  -- with a fresh symbol, say b_{i,j}, in λᵢ, …, λⱼ. This preserves the gluing rules, so we
  -- may speak of the interval of occurrence of an element."
  obtain ⟨V, k, L, hR, hI⟩ := Lax238815Proofs.LinesImplySat.step1 χ χs hφ ls hls
  -- the parts of the gluing rules
  have hk : 0 < k := hR.1
  have hline : ∀ i, i < k → IsProcessingLine χ χs (L i) := hR.2.1
  have hinit : Initial (L 0) := hR.2.2.1
  have hfinal : Final (L (k - 1)) := hR.2.2.2.1
  have hglue : ∀ i, i + 1 < k → Glue χ χs (L i) (L (i + 1)) := hR.2.2.2.2
  -- paper: "We write aᵢ for the distinguished element of λᵢ."
  -- paper: "Take any distinguished element aᵢ, with interval of occurrence λⱼ, …, λ_l. We
  -- claim that aᵢ is below the lines of λᵢ, …, λ_l"
  have hbelow : ∀ i r, i ≤ r → r < k → (L i).a ∈ (L r).dom → (L i).a ∈ (L r).below := by
    intro i r hir
    -- paper: "We proceed by induction on r with i ≤ r < l:"
    induction r, hir using Nat.le_induction with
    | base =>
      intro hik _
      -- paper: "Indeed, aᵢ is below the line of λᵢ by definition."
      exact ⟨(hline i hik).a_mem, (hline i hik).L1_le₂.refl _ (hline i hik).a_mem⟩
    | succ r hir ih =>
      intro hrk hmem
      have hrk' : r < k := Nat.lt_of_succ_lt hrk
      -- aᵢ occurs in λ_r, a line of its interval of occurrence
      have hmem' : (L i).a ∈ (L r).dom :=
        hI (L i).a i r (r + 1) hir (Nat.le_succ r) hrk
          (hline i (lt_of_le_of_lt hir hrk')).a_mem hmem
      -- paper: "we have λ_r ⊨ aᵢ ⪯₂ a_r by the induction hypothesis,"
      have h1 : (L r).str.ord (.le 2) (L i).a (L r).a := (ih hrk' hmem').2
      -- paper: "λ_r ⊨ S₂(a_r, a_{r+1}) by (G1),"
      have hG1 : (L r).str.ord (.succ 2) (L r).a (L (r + 1)).a := (hglue r hrk).G1_succ.1
      -- paper: "and thus λ_r ⊨ aᵢ ≺₂ a_{r+1} by (L1)."
      have h2 : strict ((L r).str.ord (.le 2)) (L i).a (L (r + 1)).a :=
        Lax238815Proofs.LinesImplySat.step2 (hline r hrk') hmem' (hglue r hrk).G1_mem.2.1 h1 hG1
      -- paper: "Then, by (G2), λ_{r+1} ⊨ aᵢ ≺₂ a_{r+1} as required."
      have h3 : strict ((L (r + 1)).str.ord (.le 2)) (L i).a (L (r + 1)).a :=
        Lax238815Proofs.LinesImplySat.step3 (hglue r hrk) ⟨hmem', hmem⟩
          (hglue r hrk).G1_mem.2 h2
      exact ⟨hmem, h3.1⟩
  -- paper: "and above those of λⱼ, …, λ_{i-1}. […] The 'above' direction is similar."
  have habove : ∀ i r, r < i → i < k → (L i).a ∈ (L r).dom → (L i).a ∈ (L r).above :=
    Lax238815Proofs.LinesImplySat.step4 χ χs k L hR hI
  -- paper: "In fact, by the above induction, the elements a₁, …, a_k are distinct."
  have hdist : ∀ i j, i < k → j < k → (L i).a = (L j).a → i = j := by
    -- by the "above" direction: if aᵢ = aⱼ with i < j, then aⱼ ∈ Pᵢ is strictly above aᵢ in λᵢ
    have hlt : ∀ i j, i < j → j < k → (L i).a ≠ (L j).a := by
      intro i j hij hjk heq
      have hmem : (L j).a ∈ (L i).dom := heq ▸ (hline i (lt_trans hij hjk)).a_mem
      have h := (habove j i hij hjk hmem).2
      rw [← heq] at h
      exact h.2 h.1
    intro i j hik hjk heq
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd heq (hlt i j h hjk)
    · exact h
    · exact absurd heq.symm (hlt j i h hik)
  -- paper: "Every element occurring in a line is some aᵢ."
  have hproc : ∀ i₀, i₀ < k → ∀ b ∈ (L i₀).dom, ∃ j, j < k ∧ b = (L j).a := by
    intro i₀ hi₀ b hbmem
    -- paper: "Otherwise, let b ∉ {a₁, …, a_k} have interval λᵢ, …, λⱼ."
    by_contra hcon
    have hb : ∀ l, l < k → b ≠ (L l).a := fun l hl h => hcon ⟨l, hl, h⟩
    obtain ⟨i, j, hij, hjk, hin, hi, hj⟩ :=
      Lax238815Proofs.LinesImplySat.step5 k L b i₀ hi₀ hbmem
    have hik : i < k := lt_of_le_of_lt hij hjk
    -- paper: "Then b is above the lines of all of λᵢ, …, λⱼ or below all of them:"
    have hside : (∀ l, i ≤ l → l ≤ j → b ∈ (L l).above) ∨
        (∀ l, i ≤ l → l ≤ j → b ∈ (L l).below) := by
      -- paper: "if it were above the line of λ_l but below that of λ_{l+1}, then (G3) would
      -- give b = a_{l+1}."
      have hup : ∀ l, l + 1 < k → b ∈ (L l).above → b ∈ (L (l + 1)).above := by
        intro l hl habv
        by_contra hnot
        have hG3 : b = (L (l + 1)).a := by
          by_contra hne
          exact hnot ((hglue l hl).G3_above ⟨habv, hne⟩)
        exact hb (l + 1) hl hG3
      -- paper: "A crossing from below to above is impossible too:"
      have hdown : ∀ l, l + 1 < k → b ∈ (L (l + 1)).dom → b ∈ (L l).below →
          b ∈ (L (l + 1)).below := by
        intro l hl hmem hbel
        -- paper: "b ⪯₂ a_l in λ_l implies b ≺₂ a_{l+1} there by (G1) and (L1),"
        have h1 : strict ((L l).str.ord (.le 2)) b (L (l + 1)).a :=
          Lax238815Proofs.LinesImplySat.step2 (hline l (Nat.lt_of_succ_lt hl)) hbel.1
            (hglue l hl).G1_mem.2.1 hbel.2 (hglue l hl).G1_succ.1
        -- paper: "and hence also in λ_{l+1} by (G2)."
        have h2 : strict ((L (l + 1)).str.ord (.le 2)) b (L (l + 1)).a :=
          Lax238815Proofs.LinesImplySat.step3 (hglue l hl) ⟨hbel.1, hmem⟩
            (hglue l hl).G1_mem.2 h1
        exact ⟨hmem, h2.1⟩
      -- not in the paper: `b` is above or below the line of `λᵢ`, the first line of its
      -- interval, as `⪯₂` is total there, and it keeps its side along the interval by `hup`
      -- and `hdown`
      have hbi : b ∈ (L i).dom := hin i le_rfl hij
      by_cases h : (L i).str.ord (.le 2) b (L i).a
      · right
        intro l hil
        induction l, hil using Nat.le_induction with
        | base => intro _; exact ⟨hbi, h⟩
        | succ l hil ih =>
          intro hlj
          exact hdown l (lt_of_le_of_lt hlj hjk) (hin (l + 1) (Nat.le_succ_of_le hil) hlj)
            (ih (Nat.le_of_succ_le hlj))
      · left
        intro l hil
        induction l, hil using Nat.le_induction with
        | base =>
          intro _
          exact ⟨hbi, ((hline i hik).L1_le₂.total b hbi _ (hline i hik).a_mem).resolve_left h,
            h⟩
        | succ l _ ih =>
          intro hlj
          exact hup l (lt_of_le_of_lt hlj hjk) (ih (Nat.le_of_succ_le hlj))
    rcases hside with habove_all | hbelow_all
    · -- paper: "If b is above all of them, then j = k, as by (G3) it can only leave the lines
      -- as a_{j+1}, which contradicts P_k^↑ = ∅;"
      have hjlast : j + 1 = k := by
        by_contra hne
        have hj1 : j + 1 < k := lt_of_le_of_ne (Nat.succ_le_of_lt hjk) hne
        have h1 : b ∈ (L (j + 1)).above :=
          (hglue j hj1).G3_above ⟨habove_all j hij le_rfl, hb (j + 1) hj1⟩
        exact hj hj1 h1.1
      have h2 : b ∈ (L (k - 1)).above := by
        have hkj : k - 1 = j := by rw [← hjlast]; exact Nat.add_sub_cancel j 1
        rw [hkj]
        exact habove_all j hij le_rfl
      rw [hfinal] at h2
      exact Set.notMem_empty b h2
    · -- paper: "symmetrically, if it is below all of them, then i = 1, which contradicts
      -- P₁^↓ = {a₁}."
      have hi0 : i = 0 := by
        by_contra hne
        obtain ⟨i', hi'⟩ := Nat.exists_eq_add_one_of_ne_zero hne
        have hi'k : i' + 1 < k := hi' ▸ hik
        have h1 : b ∈ (L i').below :=
          (hglue i' hi'k).G3_below
            ⟨hi' ▸ hbelow_all i le_rfl hij, hb (i' + 1) hi'k⟩
        exact hi i' hi' h1.1
      have h2 : b ∈ (L 0).below := hi0 ▸ hbelow_all i le_rfl hij
      rw [hinit] at h2
      exact hb 0 hk h2
  -- paper: "Let A := {a₁, …, a_k}, set aᵢ ≺₂ aⱼ for all i < j, so that S₂ consists of the
  -- pairs (aᵢ, aᵢ₊₁), and set tp^𝔄(aᵢ) := tp^{λᵢ}(aᵢ)."  (See `LinesImplySat.model`.)
  -- paper: "We claim the ⪯₂-order defined in 𝔄 coincides with that in the processing lines.
  -- To see this, take aⱼ, a_l ∈ Pᵢ with j < l."
  have hord2 : ∀ i j l, i < k → j < l → l < k → (L j).a ∈ (L i).dom → (L l).a ∈ (L i).dom →
      strict ((L i).str.ord (.le 2)) (L j).a (L l).a ∧
        ((L i).str.ord (.succ 2) (L j).a (L l).a ↔ l = j + 1) := by
    intro i j l hik hjl hlk hj hl
    have hjk : j < k := lt_trans hjl hlk
    -- the two elements are first compared in a suitable line `λ_r` that contains both
    have hloc : ∃ r, r < k ∧ (L j).a ∈ (L r).dom ∧ (L l).a ∈ (L r).dom ∧
        strict ((L r).str.ord (.le 2)) (L j).a (L l).a ∧
          ((L r).str.ord (.succ 2) (L j).a (L l).a ↔ l = j + 1) := by
      have hcases : (j < i ∧ i < l) ∨ i ≤ j ∨ l ≤ i :=
        (Nat.lt_or_ge j i).elim
          (fun hji => (Nat.lt_or_ge i l).elim (fun hil => Or.inl ⟨hji, hil⟩)
            (fun hli => Or.inr (Or.inr hli)))
          (fun hij => Or.inr (Or.inl hij))
      rcases hcases with ⟨hji, hil⟩ | hij | hli
      · -- paper: "If j < i < l, then, as argued above, aⱼ is below the line of λᵢ whilst a_l
        -- is above it."
        have h1 : (L j).a ∈ (L i).below := hbelow j i (le_of_lt hji) hik hj
        have h2 : (L l).a ∈ (L i).above := habove l i hil hlk hl
        -- paper: "Hence, λᵢ ⊨ aⱼ ≺₂ aᵢ ≺₂ a_l."
        have h3 : strict ((L i).str.ord (.le 2)) (L j).a (L i).a ∧
            strict ((L i).str.ord (.le 2)) (L i).a (L l).a :=
          ⟨⟨h1.2, fun h => absurd (hdist j i hjk hik
            ((hline i hik).L1_le₂.antisymm _ hj _ (hline i hik).a_mem h1.2 h)) (ne_of_lt hji)⟩,
            h2.2⟩
        -- paper: "By the above, λᵢ ⊨ ¬S₂(aⱼ, a_l) as well."
        have h4 : ¬ (L i).str.ord (.succ 2) (L j).a (L l).a := fun hs =>
          ((hline i hik).L1_succ _ hj _ hl hs).2 ⟨(L i).a, (hline i hik).a_mem, h3.1, h3.2⟩
        exact ⟨i, hik, hj, hl,
          Lax238815Proofs.LinesImplySat.strict_trans (hline i hik).L1_le₂ hj
            (hline i hik).a_mem hl h3.1 h3.2,
          fun hs => absurd hs h4,
          fun h => absurd (lt_of_lt_of_eq hil h) (not_lt_of_ge (Nat.succ_le_of_lt hji))⟩
      · -- paper: "If i ≤ j < l, we see that a_l occurs in λⱼ."
        have h1 : (L l).a ∈ (L j).dom :=
          hI (L l).a i j l hij (le_of_lt hjl) hlk hl (hline l hlk).a_mem
        -- paper: "Since aⱼ is below the line of λⱼ, whilst a_l is above it, we have that
        -- λⱼ ⊨ aⱼ ≺₂ a_l."
        have h2 : strict ((L j).str.ord (.le 2)) (L j).a (L l).a := (habove l j hjl hlk h1).2
        -- paper: "Now, by (G1), λⱼ ⊨ S₂(aⱼ, a_{j+1})."
        have hj1 : j + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hjl) hlk
        have hG1 : (L j).str.ord (.succ 2) (L j).a (L (j + 1)).a := (hglue j hj1).G1_succ.1
        -- paper: "Thus, by (L1), λⱼ ⊨ S₂(aⱼ, a_l) exactly when l = j+1."
        have h3 : (L j).str.ord (.succ 2) (L j).a (L l).a ↔ l = j + 1 :=
          (Lax238815Proofs.LinesImplySat.step6 (hline j hjk) (hglue j hj1).G1_mem.2.1 h1 h2
            hG1).trans
            ⟨fun h => hdist l (j + 1) hlk hj1 h, fun h => congrArg (fun n => (L n).a) h⟩
        exact ⟨j, hjk, (hline j hjk).a_mem, h1, h2, h3⟩
      · -- paper: "The case j < l ≤ i is then symmetric."
        -- l ≥ 1, as j < l; write l = l' + 1
        obtain ⟨l', hl'⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hjl))
        subst hl'
        -- aⱼ occurs in λ_l, which lies between λⱼ and λᵢ (single interval)
        have h1 : (L j).a ∈ (L (l' + 1)).dom :=
          hI (L j).a j (l' + 1) i (le_of_lt hjl) hli hik (hline j hjk).a_mem hj
        -- aⱼ is below the line of λ_l
        have h2 : (L (l' + 1)).str.ord (.le 2) (L j).a (L (l' + 1)).a :=
          (hbelow j (l' + 1) (le_of_lt hjl) hlk h1).2
        -- (G1): λ_l ⊨ S₂(a_{l-1}, a_l)
        have hG1 : (L (l' + 1)).str.ord (.succ 2) (L l').a (L (l' + 1)).a :=
          (hglue l' hlk).G1_succ.2
        -- (L1): λ_l ⊨ aⱼ ≺₂ a_l, and S₂(aⱼ, a_l) exactly when aⱼ = a_{l-1}
        have h3 := Lax238815Proofs.LinesImplySat.step7 (hline (l' + 1) hlk)
          (hglue l' hlk).G1_mem.1.2 h1 h2
          (fun h => absurd (hdist j (l' + 1) hjk hlk h) (ne_of_lt hjl)) hG1
        exact ⟨l' + 1, hlk, h1, (hline (l' + 1) hlk).a_mem, h3.1, h3.2.trans
          ⟨fun h => congrArg (· + 1) (hdist j l' hjk (Nat.lt_of_succ_lt hlk) h).symm,
            fun h => congrArg (fun n => (L n).a) (Nat.succ_injective h).symm⟩⟩
    obtain ⟨r, hrk, hjr, hlr, hstr, hsucc⟩ := hloc
    -- paper: "By (G2) this is consistent throughout all λᵢ in which aⱼ and a_l appear."
    have h5 := Lax238815Proofs.LinesImplySat.step8 χ χs k L hR hI i r hik hrk (L j).a ⟨hj, hjr⟩
      (L l).a ⟨hl, hlr⟩
    exact ⟨h5.1 hstr, h5.2.symm.trans hsucc⟩
  -- paper: "For ⪯₁, we pick an injection 𝐱 : A → ℚ and let b ⪯₁ c if and only if
  -- 𝐱(b) ≤ 𝐱(c). We define 𝐱 on P₁, P₂, … in turn."
  have hplace : ∀ n, n < k → ∃ x : V → ℚ, Set.InjOn x {b | ∃ i, i ≤ n ∧ b ∈ (L i).dom} ∧
      ∀ i, i ≤ n → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom,
        ((L i).str.ord (.le 1) b c ↔ x b ≤ x c) := by
    intro n
    induction n with
    | zero =>
      intro h0
      -- not in the paper: the first line is placed with no element placed before it
      obtain ⟨x', -, hinj', hx'⟩ := Lax238815Proofs.LinesImplySat.step9 (hline 0 h0) ∅
        Set.finite_empty (fun _ => 0) (Set.injOn_empty _)
        (fun b hb => absurd hb.2 (Set.notMem_empty b))
      refine ⟨x', hinj'.mono ?_, ?_⟩
      · rintro b ⟨i, hi, hb⟩
        exact Or.inr (Nat.le_zero.mp hi ▸ hb)
      · intro i hi
        rw [Nat.le_zero.mp hi]
        exact hx'
    | succ n ih =>
      intro hn
      obtain ⟨x, hinj, hx⟩ := ih (Nat.lt_of_succ_lt hn)
      -- paper: "When we reach Pᵢ₊₁, its elements placed so far are those it shares with Pᵢ,
      -- as each has a single interval of occurrence."
      have hshared : ∀ b ∈ (L (n + 1)).dom, (∃ i, i ≤ n ∧ b ∈ (L i).dom) → b ∈ (L n).dom := by
        rintro b hb ⟨i, hi, hbi⟩
        exact hI b i n (n + 1) hi (Nat.le_succ n) hn hbi hb
      have hagree : ∀ b ∈ (L (n + 1)).dom ∩ {b | ∃ i, i ≤ n ∧ b ∈ (L i).dom},
          ∀ c ∈ (L (n + 1)).dom ∩ {b | ∃ i, i ≤ n ∧ b ∈ (L i).dom},
          ((L (n + 1)).str.ord (.le 1) b c ↔ x b ≤ x c) := by
        intro b hb c hc
        have hb' : b ∈ (L n).dom := hshared b hb.1 hb.2
        have hc' : c ∈ (L n).dom := hshared c hc.1 hc.2
        -- paper: "They are placed in the order of λᵢ,"
        have h1 : (L n).str.ord (.le 1) b c ↔ x b ≤ x c := hx n le_rfl b hb' c hc'
        -- paper: "and thus also that of λᵢ₊₁ by (G2)."
        have hG2 : (L n).str.ord (.le 1) b c ↔ (L (n + 1)).str.ord (.le 1) b c :=
          (hglue n hn).G2_same.2 (.le 1) (Or.inl rfl) b ⟨hb', hb.1⟩ c ⟨hc', hc.1⟩
        exact hG2.symm.trans h1
      -- paper: "As ℚ is dense, we can place the remaining elements of Pᵢ₊₁ at fresh positions
      -- so that 𝐱 respects the order of λᵢ₊₁."
      -- not in the paper: the elements placed so far are finitely many, as every line is finite
      obtain ⟨x', hx'S, hinj', hx'⟩ := Lax238815Proofs.LinesImplySat.step9 (hline (n + 1) hn)
        {b | ∃ i, i ≤ n ∧ b ∈ (L i).dom}
        (Lax238815Proofs.LinesImplySat.placed_finite χ χs k L hline n (Nat.lt_of_succ_lt hn))
        x hinj hagree
      refine ⟨x', hinj'.mono ?_, ?_⟩
      · rintro b ⟨i, hi, hb⟩
        rcases Nat.lt_or_eq_of_le hi with h | h
        · exact Or.inl ⟨i, Nat.le_of_lt_succ h, hb⟩
        · exact Or.inr (h ▸ hb)
      · intro i hi b hb c hc
        rcases Nat.lt_or_eq_of_le hi with h | h
        · rw [hx'S b ⟨i, Nat.le_of_lt_succ h, hb⟩, hx'S c ⟨i, Nat.le_of_lt_succ h, hc⟩]
          exact hx i (Nat.le_of_lt_succ h) b hb c hc
        · subst h
          exact hx' b hb c hc
  obtain ⟨x, hxinj, hxall⟩ := hplace (k - 1) (Nat.sub_lt hk Nat.one_pos)
  -- paper: "Hence 𝐱 respects ⪯₁ in every line."
  have hx : ∀ i, i < k → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom,
      ((L i).str.ord (.le 1) b c ↔ x b ≤ x c) :=
    fun i hi => hxall i (Nat.le_sub_one_of_lt hi)
  -- 𝐱 is injective on the distinguished elements
  have hxa : ∀ i j, i < k → j < k → x (L i).a = x (L j).a → i = j := fun i j hi hj h =>
    hdist i j hi hj (hxinj ⟨i, Nat.le_sub_one_of_lt hi, (hline i hi).a_mem⟩
      ⟨j, Nat.le_sub_one_of_lt hj, (hline j hj).a_mem⟩ h)
  -- paper: "For all i, α and η, the set Bᵢ^{↓,η}(α) consists of the up to m+1 leftmost
  -- (η = min) or rightmost (η = max) elements of 1-type α among a₁, …, aᵢ in 𝔄,"
  have _hextb : ∀ i, i < k → ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
      (L i).ofType (scott χ χs) α ((L i).B .below η) =
        extremal (Lax238815Proofs.LinesImplySat.byX x) (m + 1) η
          (Lax238815Proofs.LinesImplySat.Low χ χs L i α) := by
    intro i
    -- paper: "and propagates by induction, upwards for ↓"
    induction i with
    | zero =>
      intro h0
      -- paper: "This holds for B₁^{↓,η}(α) […] by (L2), as P₁^↓ = {a₁}"
      exact Lax238815Proofs.LinesImplySat.step10 χ χs L (hline 0 h0) hinit x (hx 0 h0)
    | succ i ih =>
      intro hi α hα η
      have hi' : i < k := Nat.lt_of_succ_lt hi
      -- paper: "For instance, Bᵢ₊₁^{↓,min}(α) consists of the m+1 leftmost elements of
      -- Bᵢ^{↓,min}(α) ∪ T_{i,α} ⊆ Pᵢ in λᵢ, i.e. in 𝐱,"
      have hG4 := Lax238815Proofs.LinesImplySat.step12 χ χs L i (hline i hi') (hglue i hi) x
        (hx i hi') α hα η
      -- paper: "and hence of the m+1 leftmost elements of 1-type α among a₁, …, aᵢ₊₁."
      have h2 := Lax238815Proofs.LinesImplySat.step13 χ χs hφ k L i hi (hglue i hi) x hxa α η
        (ih hi' α hα η)
      exact hG4.trans h2
  -- paper: "and Bᵢ^{↑,η}(α) of those among aᵢ₊₁, …, a_k."
  have hexta : ∀ i, i < k → ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
      (L i).ofType (scott χ χs) α ((L i).B .above η) =
        extremal (Lax238815Proofs.LinesImplySat.byX x) (m + 1) η
          (Lax238815Proofs.LinesImplySat.High χ χs k L i α) := by
    -- paper: "and propagates by induction, […] downwards for ↑, using (G4)."
    -- the downward induction on i is an induction on the distance k - 1 - i to the last line
    have hdownwards : ∀ d i, i + d + 1 = k → ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
        (L i).ofType (scott χ χs) α ((L i).B .above η) =
          extremal (Lax238815Proofs.LinesImplySat.byX x) (m + 1) η
            (Lax238815Proofs.LinesImplySat.High χ χs k L i α) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hik : i = k - 1 := by
          rw [← hi]
          exact (Nat.add_sub_cancel (i + 0) 1).symm
        subst hik
        -- paper: "This holds for […] B_k^{↑,η}(α) by (L2), as […] P_k^↑ = ∅"
        exact Lax238815Proofs.LinesImplySat.step11 χ χs k L
          (hline (k - 1) (Nat.sub_lt hk Nat.one_pos)) hfinal x
      | succ d ih =>
        intro i hi α hα η
        have hi1 : i + 1 < k :=
          lt_of_lt_of_eq (Nat.succ_lt_succ (Nat.lt_add_of_pos_right (Nat.succ_pos d))) hi
        have hi2 : i + 1 + d + 1 = k := by
          rw [Nat.add_right_comm i 1 d, Nat.add_assoc i d 1]
          exact hi
        exact Lax238815Proofs.LinesImplySat.step14 χ χs hφ k L i hi1 (hline (i + 1) hi1)
          (hglue i hi1) x (hx (i + 1) hi1) hxa α hα η (ih (i + 1) hi2 α hα η)
    intro i hi
    have hsum : i + (k - 1 - i) + 1 = k := by
      rw [Nat.add_sub_cancel' (Nat.le_sub_one_of_lt hi)]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt hk)
    exact hdownwards (k - 1 - i) i hsum
  -- paper: "Distinct elements occurring together in a line take their 2-type from it. That is
  -- to say, if a, b ∈ Pᵢ, then tp^𝔄(a, b) = tp^{λᵢ}(a, b)."  (See `LinesImplySat.model`.)
  -- paper: "By (G2), this is well defined, as all lines in the intersection of the elements'
  -- intervals of occurrence agree on it."
  have hwd : ∀ i j, i < k → j < k → ∀ b ∈ (L i).dom ∩ (L j).dom, ∀ c ∈ (L i).dom ∩ (L j).dom,
      tp2 O (scott χ χs) (L i).str b c = tp2 O (scott χ χs) (L j).str b c :=
    Lax238815Proofs.LinesImplySat.step15 χ χs hφ k L hR hI
  -- paper: "In particular, by (L3), each aᵢ finds in λᵢ a witness w ∈ wst^{λᵢ}(aᵢ) for every
  -- χ_t,"
  have hwit : ∀ i, i < k → ∀ t : Fin m, ∃ w ∈ (L i).wst (L i).a,
      (L i).str.Sat (asg (L i).a w) (χs t) := fun i hi => (hline i hi).L3
  -- paper: "and by (L1), all types assigned so far entail χ."
  have hchi : ∀ i, i < k → ∀ b ∈ (L i).dom, ∀ c ∈ (L i).dom,
      (L i).str.Sat (asg b c) χ := by
    intro i hi b hb c hc
    by_cases hbc : b = c
    · subst hbc
      exact (hline i hi).L1_one b hb
    · exact (hline i hi).L1_two b hb c hc hbc
  -- paper: "It remains to assign 2-types to pairs aᵢ, aⱼ with i < j that never occur
  -- together."
  have hrest : ∀ i j, i < j → j < k → ¬ Lax238815Proofs.LinesImplySat.Together k L i j →
      ∃ b, Lax238815Proofs.LinesImplySat.Fits χ χs L x i j b := by
    intro i j hij hjk hnever
    have hi1 : i + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hij) hjk
    have hik : i < k := Nat.lt_of_succ_lt hi1
    -- paper: "By (G1), aᵢ occurs in λᵢ₊₁, and hence aⱼ does not;"
    have hai : (L i).a ∈ (L (i + 1)).dom := (hglue i hi1).G1_mem.1.2
    have haj : (L j).a ∉ (L (i + 1)).dom := fun h => hnever ⟨i + 1, hi1, hai, h⟩
    -- paper: "thus j > i+1, and aᵢ₊₁ ≺₂ aⱼ."
    have hij1 : i + 1 < j := lt_of_le_of_ne (Nat.succ_le_of_lt hij)
      (fun h => haj (h ▸ (hline (i + 1) hi1).a_mem))
    -- paper: "Let α := tp^𝔄(aⱼ)."
    obtain ⟨α, hαj⟩ : ∃ α, tp1 O (scott χ χs) (L j).str (L j).a = α := ⟨_, rfl⟩
    -- not in the paper: `α` is a `1`-type over the signature of `φ`
    have hα : α ∈ oneTypes O (scott χ χs) :=
      hαj ▸ Lax238815Proofs.LinesImplySat.realised_type χ χs hφ (hline j hjk)
        (hline j hjk).a_mem
    -- paper: "By the claim on extremal elements, Bᵢ₊₁^{↑,min}(α) and Bᵢ₊₁^{↑,max}(α) consist
    -- of m+1 elements each, all to the left and all to the right of aⱼ, respectively."
    have hsets := Lax238815Proofs.LinesImplySat.step16 χ χs k L (i + 1) j hij1 hjk
      (hline (i + 1) hi1) x hxa haj α hαj (fun η => hexta (i + 1) hi1 α hα η)
    -- paper: "Pick b from the former if 𝐱(aⱼ) < 𝐱(aᵢ), and from the latter otherwise."
    obtain ⟨η, b, hηmin, hηmax, hb⟩ : ∃ η b, (x (L j).a < x (L i).a → η = Extreme.min) ∧
        (¬ x (L j).a < x (L i).a → η = Extreme.max) ∧
        b ∈ (L (i + 1)).ofType (scott χ χs) α ((L (i + 1)).B .above η) := by
      by_cases hlt : x (L j).a < x (L i).a
      · obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero
          (ne_of_eq_of_ne hsets.1 (Nat.succ_ne_zero m))
        exact ⟨.min, b, fun _ => rfl, fun h => absurd hlt h, hb⟩
      · obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero
          (ne_of_eq_of_ne hsets.2.2.1 (Nat.succ_ne_zero m))
        exact ⟨.max, b, fun h => absurd h hlt, fun _ => rfl, hb⟩
    -- b ∈ Pᵢ₊₁, as the extremal sets of a line are subsets of its domain
    have hbP : b ∈ (L (i + 1)).dom := (hline (i + 1) hi1).B_sub .above η hb.1
    -- paper: "Then b has the 1-type of aⱼ"
    have htype : tp1 O (scott χ χs) (L (i + 1)).str b =
        tp1 O (scott χ χs) (L j).str (L j).a := hb.2.trans hαj.symm
    -- paper: "and lies on the same ⪯₁-side of aᵢ,"
    have hsame : (x b < x (L i).a ↔ x (L j).a < x (L i).a) ∧
        (x (L i).a < x b ↔ x (L i).a < x (L j).a) := by
      by_cases hlt : x (L j).a < x (L i).a
      · have hbj : x b < x (L j).a := hsets.2.1 b (hηmin hlt ▸ hb)
        exact ⟨⟨fun _ => hlt, fun _ => lt_trans hbj hlt⟩,
          ⟨fun h => absurd (lt_trans hbj hlt) (not_lt_of_gt h),
            fun h => absurd hlt (not_lt_of_gt h)⟩⟩
      · have hjb : x (L j).a < x b := hsets.2.2.2 b (hηmax hlt ▸ hb)
        have hij' : x (L i).a < x (L j).a :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun h => absurd (hxa i j hik hjk h) (ne_of_lt hij))
        exact ⟨⟨fun h => absurd (lt_trans hij' hjb) (not_lt_of_gt h), fun h => absurd h hlt⟩,
          ⟨fun _ => hij', fun _ => lt_trans hij' hjb⟩⟩
    -- paper: "and aᵢ ≺₂ aᵢ₊₁ ≺₂ b holds in λᵢ₊₁,"
    have hchain : strict ((L (i + 1)).str.ord (.le 2)) (L i).a (L (i + 1)).a ∧
        strict ((L (i + 1)).str.ord (.le 2)) (L (i + 1)).a b :=
      Lax238815Proofs.LinesImplySat.step17 χ χs (hline (i + 1) hi1) (hglue i hi1) α hα η b hb
    -- paper: "so b is not the S₂-successor of aᵢ."
    have hnosucc : ¬ (L (i + 1)).str.ord (.succ 2) (L i).a b := fun hs =>
      ((hline (i + 1) hi1).L1_succ _ hai _ hbP hs).2
        ⟨(L (i + 1)).a, (hline (i + 1) hi1).a_mem, hchain.1, hchain.2⟩
    -- paper: "We may therefore set tp^𝔄(aᵢ, aⱼ) := tp^{λᵢ₊₁}(aᵢ, b), which respects the orders
    -- of 𝔄"
    have horders : ((L (i + 1)).str.ord (.le 1) (L i).a b ↔ x (L i).a ≤ x (L j).a) ∧
        ((L (i + 1)).str.ord (.le 1) b (L i).a ↔ x (L j).a ≤ x (L i).a) :=
      ⟨(hx (i + 1) hi1 _ hai b hbP).trans
          (not_lt.symm.trans ((not_congr hsame.1).trans not_lt)),
        (hx (i + 1) hi1 b hbP _ hai).trans
          (not_lt.symm.trans ((not_congr hsame.2).trans not_lt))⟩
    -- paper: "and, by (L1), entails χ."
    have hL1 : (L (i + 1)).str.Sat (asg (L i).a b) χ ∧ (L (i + 1)).str.Sat (asg b (L i).a) χ :=
      ⟨hchi (i + 1) hi1 _ hai b hbP, hchi (i + 1) hi1 b hbP _ hai⟩
    exact ⟨b, hbP, htype, horders.1, horders.2,
      Lax238815Proofs.LinesImplySat.strict_trans (hline (i + 1) hi1).L1_le₂ hai
        (hline (i + 1) hi1).a_mem hbP hchain.1 hchain.2,
      hnosucc, hL1.1, hL1.2⟩
  -- the elements picked for the pairs that never occur together
  have : Nonempty V := ⟨(L 0).a⟩
  choose! pick hpick using hrest
  -- not in the paper: 𝔄 is ordered (`⪯₁` and `⪯₂` are linear orders, `S₂` is the successor
  -- relation of `⪯₂`), as the definition of a finite model asks
  have hordered : Ordered O (Lax238815Proofs.LinesImplySat.model k hk L x pick) :=
    Lax238815Proofs.LinesImplySat.model_ordered k hk L x pick hxa
  -- paper: "This completes 𝔄, and we have 𝔄 ⊨ φ."
  have hmodels : (Lax238815Proofs.LinesImplySat.model k hk L x pick).Models (scott χ χs) :=
    Lax238815Proofs.LinesImplySat.step18 χ χs hφ k hk L hR hproc hord2 x hx hwd hwit hchi
      pick hpick
  exact ⟨Fin k, inferInstance, ⟨⟨0, hk⟩⟩, _, hordered, hmodels⟩

end Lax238815Proofs
