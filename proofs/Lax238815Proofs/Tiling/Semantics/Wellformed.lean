import Lax238815Proofs.Tiling.Sentence
import Lax238815.InvarianceReduction
import Mathlib.Tactic

/-!
# The syntax of the sentence of a bounded tiling instance

The sentence of a bounded tiling instance is a sentence of the two-variable fragment without
counting quantifiers and without distinguished symbols (`tilingSentence_mem_FO2`); all its
atoms are unary predicates other than `0` applied to a variable (`unaryAtoms_tilingSentence`),
so, by the definition of `UnaryAtoms`, it has no constants and no equality, and its predicates
are unary (`tilingSentence_unaryAuxiliary`). Its negation is again a sentence of the two-variable
fragment without distinguished symbols in which the name `0` does not occur
(`neg_tilingSentence_mem_FO2`, `zero_notMem_preds_neg`), and the implication from its double
negation to the sentence `psiMax 0` is a sentence of the two-variable fragment over the
distinguished symbol `⪯₁` (`invSentence_mem_FO2`). All this holds for every tiling system,
every number `m` of digits and every word `c`.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.BoundedTiling Lax238815.InvarianceReduction

/-- A formula with unary atoms: a formula without counting quantifiers all of whose atoms
are of the form `P(v)`, for a predicate name `P ≠ 0` and a variable `v`. -/
def UnaryAtoms (φ : Formula ℕ ℕ) : Prop :=
  φ.CountingFree ∧ ∀ a ∈ φ.atoms, ∃ P v, P ≠ 0 ∧ a = Atom.rel P [Term.var v]

namespace UnaryAtoms

variable {φ ψ : Formula ℕ ℕ}

/-- The formula `⊤` has unary atoms: it has no atoms. -/
theorem verum : UnaryAtoms (.verum : Formula ℕ ℕ) :=
  ⟨trivial, fun _ h => absurd h (by simp [Formula.atoms])⟩

/-- Negation preserves unary atoms. -/
theorem neg (h : UnaryAtoms φ) : UnaryAtoms (.neg φ) := h

/-- Conjunction preserves unary atoms. -/
theorem and (h : UnaryAtoms φ) (h' : UnaryAtoms ψ) : UnaryAtoms (.and φ ψ) :=
  ⟨⟨h.1, h'.1⟩, fun a ha => ha.elim (h.2 a) (h'.2 a)⟩

/-- Disjunction preserves unary atoms. -/
theorem or (h : UnaryAtoms φ) (h' : UnaryAtoms ψ) : UnaryAtoms (.or φ ψ) :=
  ⟨⟨h.1, h'.1⟩, fun a ha => ha.elim (h.2 a) (h'.2 a)⟩

/-- Existential quantification preserves unary atoms. -/
theorem ex (v : Var) (h : UnaryAtoms φ) : UnaryAtoms (.ex v φ) := h

/-- Universal quantification preserves unary atoms. -/
theorem all (v : Var) (h : UnaryAtoms φ) : UnaryAtoms (.all v φ) := h

/-- Implication preserves unary atoms. -/
theorem imp (h : UnaryAtoms φ) (h' : UnaryAtoms ψ) : UnaryAtoms (Formula.imp φ ψ) := h.neg.or h'

/-- Equivalence preserves unary atoms. -/
theorem iff (h : UnaryAtoms φ) (h' : UnaryAtoms ψ) : UnaryAtoms (Formula.iff φ ψ) :=
  (h.imp h').and (h'.imp h)

/-- A conjunction of a list of formulas with unary atoms has unary atoms. -/
theorem bigAnd {l : List (Formula ℕ ℕ)} (h : ∀ φ ∈ l, UnaryAtoms φ) :
    UnaryAtoms (Formula.bigAnd l) := by
  induction l with
  | nil => exact verum
  | cons φ l ih =>
    exact (h φ (by simp)).and (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- A disjunction of a list of formulas with unary atoms has unary atoms. -/
theorem bigOr {l : List (Formula ℕ ℕ)} (h : ∀ φ ∈ l, UnaryAtoms φ) :
    UnaryAtoms (Formula.bigOr l) := by
  induction l with
  | nil => exact verum.neg
  | cons φ l ih =>
    exact (h φ (by simp)).or (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- A formula with unary atoms has no distinguished symbols. -/
theorem ordSyms (h : UnaryAtoms φ) : φ.ordSyms = ∅ := by
  ext o
  simp only [Formula.ordSyms, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨s, t, hst⟩
  obtain ⟨P, v, -, hP⟩ := h.2 _ hst
  cases hP

/-- A formula with unary atoms has no constants. -/
theorem consts (h : UnaryAtoms φ) : φ.consts = ∅ := by
  ext c
  simp only [Formula.consts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, ha, hc⟩
  obtain ⟨P, v, -, rfl⟩ := h.2 _ ha
  simp [Atom.consts, Atom.terms, Term.consts] at hc

/-- Every predicate that occurs in a formula with unary atoms has a name other than `0` and
occurs at arity one. -/
theorem preds (h : UnaryAtoms φ) {p : ℕ × ℕ} (hp : p ∈ φ.preds) : p.1 ≠ 0 ∧ p.2 = 1 := by
  obtain ⟨ts, hts, hlen⟩ := hp
  obtain ⟨P, v, hP, heq⟩ := h.2 _ hts
  cases heq
  exact ⟨hP, by simpa using hlen.symm⟩

/-- A formula with unary atoms has no constants, and its predicates are unary. -/
theorem unaryAuxiliary (h : UnaryAtoms φ) : φ.UnaryAuxiliary :=
  ⟨h.consts, fun _ hp => (h.preds hp).2⟩

/-- The predicate name `0` does not occur, at any arity, in a formula with unary atoms. -/
theorem zero_notMem (h : UnaryAtoms φ) (a : ℕ) : ((0 : ℕ), a) ∉ φ.preds :=
  fun hp => (h.preds hp).1 rfl

end UnaryAtoms

/-! ### The pieces of the sentence have unary atoms -/

/-- The predicate name `name tag i` is never `0`. -/
theorem name_ne_zero (tag i : ℕ) : name tag i ≠ 0 := by
  unfold name
  omega

/-- The atom `P(v)` with `P ≠ 0` has unary atoms. -/
theorem unaryAtoms_unary {P : ℕ} (hP : P ≠ 0) (v : Var) : UnaryAtoms (unary P v) :=
  ⟨trivial, fun _ ha => ⟨P, v, hP, ha⟩⟩

/-- The formula `col j v` has unary atoms. -/
theorem unaryAtoms_col (j : ℕ) (v : Var) : UnaryAtoms (col j v) :=
  unaryAtoms_unary (name_ne_zero _ _) v

section Coordinate

variable {N : ℕ → ℕ} (hN : ∀ i, N i ≠ 0)
include hN

/-- The formula `digit N i v` has unary atoms, if no name `N i` is `0`. -/
theorem unaryAtoms_digit (i : ℕ) (v : Var) : UnaryAtoms (digit N i v) := unaryAtoms_unary (hN i) v

/-- The formula `zero N m v` has unary atoms, if no name `N i` is `0`. -/
theorem unaryAtoms_zero (m : ℕ) (v : Var) : UnaryAtoms (zero N m v) := by
  refine UnaryAtoms.bigAnd fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact (unaryAtoms_digit hN i v).neg

/-- The formula `ones N m v` has unary atoms, if no name `N i` is `0`. -/
theorem unaryAtoms_ones (m : ℕ) (v : Var) : UnaryAtoms (ones N m v) := by
  refine UnaryAtoms.bigAnd fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact unaryAtoms_digit hN i v

/-- The formula `equals N m i v` has unary atoms, if no name `N i` is `0`. -/
theorem unaryAtoms_equals (m i : ℕ) (v : Var) : UnaryAtoms (equals N m i v) := by
  refine UnaryAtoms.bigAnd fun φ hφ => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
  split_ifs
  · exact unaryAtoms_digit hN b v
  · exact (unaryAtoms_digit hN b v).neg

/-- The formula `same N m` has unary atoms, if no name `N i` is `0`. -/
theorem unaryAtoms_same (m : ℕ) : UnaryAtoms (same N m) := by
  refine UnaryAtoms.bigAnd fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact (unaryAtoms_digit hN i .x).iff (unaryAtoms_digit hN i .y)

/-- The formula `next N m` has unary atoms, if no name `N i` is `0`. -/
theorem unaryAtoms_next (m : ℕ) : UnaryAtoms (next N m) := by
  refine UnaryAtoms.bigAnd fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact ((unaryAtoms_digit hN i .y).iff (unaryAtoms_digit hN i .x).neg).iff
    (unaryAtoms_ones hN i .x)

end Coordinate

/-- No name of a column predicate is `0`. -/
theorem xName_ne_zero (i : ℕ) : xName i ≠ 0 := name_ne_zero _ _

/-- No name of a row predicate is `0`. -/
theorem yName_ne_zero (i : ℕ) : yName i ≠ 0 := name_ne_zero _ _

/-- The formula `right m` has unary atoms. -/
theorem unaryAtoms_right (m : ℕ) : UnaryAtoms (right m) :=
  (unaryAtoms_next xName_ne_zero m).and (unaryAtoms_same yName_ne_zero m)

/-- The formula `above m` has unary atoms. -/
theorem unaryAtoms_above (m : ℕ) : UnaryAtoms (above m) :=
  (unaryAtoms_next yName_ne_zero m).and (unaryAtoms_same xName_ne_zero m)

/-- The conjunct `origin m` has unary atoms. -/
theorem unaryAtoms_origin (m : ℕ) : UnaryAtoms (origin m) :=
  ((unaryAtoms_zero xName_ne_zero m .x).and (unaryAtoms_zero yName_ne_zero m .x)).ex .x

/-- The conjunct `hasRight m` has unary atoms. -/
theorem unaryAtoms_hasRight (m : ℕ) : UnaryAtoms (hasRight m) := ((unaryAtoms_right m).ex .y).all .x

/-- The conjunct `hasAbove m` has unary atoms. -/
theorem unaryAtoms_hasAbove (m : ℕ) : UnaryAtoms (hasAbove m) := ((unaryAtoms_above m).ex .y).all .x

/-- The conjunct `coloured k` has unary atoms. -/
theorem unaryAtoms_coloured (k : ℕ) : UnaryAtoms (coloured k) := by
  refine (UnaryAtoms.bigOr fun φ hφ => ?_).all .x
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
  exact unaryAtoms_col j .x

/-- The conjunct `noRight m a b` has unary atoms. -/
theorem unaryAtoms_noRight (m a b : ℕ) : UnaryAtoms (noRight m a b) :=
  (((((unaryAtoms_ones xName_ne_zero m .x).neg.and (unaryAtoms_right m)).and
    (unaryAtoms_col a .x)).imp (unaryAtoms_col b .y).neg).all .y).all .x

/-- The conjunct `noAbove m a b` has unary atoms. -/
theorem unaryAtoms_noAbove (m a b : ℕ) : UnaryAtoms (noAbove m a b) :=
  (((((unaryAtoms_ones yName_ne_zero m .x).neg.and (unaryAtoms_above m)).and
    (unaryAtoms_col a .x)).imp (unaryAtoms_col b .y).neg).all .y).all .x

/-- The conjunct `initial m i a` has unary atoms. -/
theorem unaryAtoms_initial (m i a : ℕ) : UnaryAtoms (initial m i a) :=
  (((unaryAtoms_equals xName_ne_zero m i .x).and (unaryAtoms_zero yName_ne_zero m .x)).imp
    (unaryAtoms_col a .x)).all .x

/-- The conjuncts of the sentence, by kind. -/
theorem mem_conjuncts {k : ℕ} {T : TilingSystem (Fin k)} {m : ℕ} {c : List (Fin k)}
    {φ : Formula ℕ ℕ} :
    φ ∈ conjuncts T m c ↔
      φ = origin m ∨ φ = hasRight m ∨ φ = hasAbove m ∨ φ = coloured k ∨
        (∃ p ∈ forbidden T.H, φ = noRight m p.1 p.2) ∨
        (∃ p ∈ forbidden T.V, φ = noAbove m p.1 p.2) ∨
        ∃ p ∈ c.zipIdx, φ = initial m p.2 p.1 := by
  simp only [conjuncts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, eq_comm (a := φ), or_assoc]

variable {k : ℕ} (T : TilingSystem (Fin k)) (m : ℕ) (c : List (Fin k))

/-- The sentence of a bounded tiling instance has no counting quantifiers, and each of its
atoms is a predicate with a name other than `0` applied to a variable. -/
theorem unaryAtoms_tilingSentence : UnaryAtoms (tilingSentence T m c) := by
  refine UnaryAtoms.bigAnd fun φ hφ => ?_
  rcases mem_conjuncts.1 hφ with rfl | rfl | rfl | rfl | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact unaryAtoms_origin m
  · exact unaryAtoms_hasRight m
  · exact unaryAtoms_hasAbove m
  · exact unaryAtoms_coloured k
  · exact unaryAtoms_noRight m _ _
  · exact unaryAtoms_noAbove m _ _
  · exact unaryAtoms_initial m _ _

/-! ### Free variables -/

/-- The free variables of a conjunction of a list lie in every set that contains the free
variables of its members. -/
theorem freeVars_bigAnd_subset {l : List (Formula ℕ ℕ)} {S : Set Var}
    (h : ∀ φ ∈ l, φ.freeVars ⊆ S) : (Formula.bigAnd l).freeVars ⊆ S := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.freeVars]
  | cons φ l ih =>
    exact Set.union_subset (h φ (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- The free variables of a disjunction of a list lie in every set that contains the free
variables of its members. -/
theorem freeVars_bigOr_subset {l : List (Formula ℕ ℕ)} {S : Set Var}
    (h : ∀ φ ∈ l, φ.freeVars ⊆ S) : (Formula.bigOr l).freeVars ⊆ S := by
  induction l with
  | nil => simp [Formula.bigOr, Formula.freeVars]
  | cons φ l ih =>
    exact Set.union_subset (h φ (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

/-- The only free variable of the atom `P(v)` is `v`. -/
theorem freeVars_unary (P : ℕ) (v : Var) : (unary P v).freeVars = {v} := by
  ext w
  simp [unary, Formula.rel, Formula.freeVars, Atom.vars, Atom.terms, Term.vars]

/-- The only variable that can be free in `zero N m v` is `v`. -/
theorem freeVars_zero (N : ℕ → ℕ) (m : ℕ) (v : Var) : (zero N m v).freeVars ⊆ {v} := by
  refine freeVars_bigAnd_subset fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact (freeVars_unary _ v).subset

/-- The only variable that can be free in `equals N m i v` is `v`. -/
theorem freeVars_equals (N : ℕ → ℕ) (m i : ℕ) (v : Var) :
    (equals N m i v).freeVars ⊆ {v} := by
  refine freeVars_bigAnd_subset fun φ hφ => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
  split_ifs <;> exact (freeVars_unary _ v).subset

/-- If `v` is the only variable that can be free in `φ`, then no variable is free in `φ`
once `v` is bound. -/
theorem freeVars_sdiff_eq_empty {φ : Formula ℕ ℕ} {v : Var} (h : φ.freeVars ⊆ {v}) :
    (φ.freeVars \ {v} : Set Var) = ∅ :=
  Set.sdiff_eq_empty.2 h

/-- Removing `y` and `x` from a set of variables leaves nothing: there are no other
variables. -/
theorem diff_diff_eq_empty (S : Set Var) : (S \ {Var.y}) \ {Var.x} = ∅ := by
  ext v
  cases v <;> simp

/-- The conjunct `origin m` has no free variables. -/
theorem isSentence_origin : (origin m).IsSentence :=
  freeVars_sdiff_eq_empty
    (Set.union_subset (freeVars_zero xName m .x) (freeVars_zero yName m .x))

/-- The conjunct `hasRight m` has no free variables. -/
theorem isSentence_hasRight : (hasRight m).IsSentence := diff_diff_eq_empty _

/-- The conjunct `hasAbove m` has no free variables. -/
theorem isSentence_hasAbove : (hasAbove m).IsSentence := diff_diff_eq_empty _

/-- The conjunct `coloured k` has no free variables. -/
theorem isSentence_coloured : (coloured k).IsSentence := by
  refine freeVars_sdiff_eq_empty (freeVars_bigOr_subset fun φ hφ => ?_)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
  exact (freeVars_unary _ .x).subset

/-- The conjunct `noRight m a b` has no free variables. -/
theorem isSentence_noRight (a b : ℕ) : (noRight m a b).IsSentence := diff_diff_eq_empty _

/-- The conjunct `noAbove m a b` has no free variables. -/
theorem isSentence_noAbove (a b : ℕ) : (noAbove m a b).IsSentence := diff_diff_eq_empty _

/-- The conjunct `initial m i a` has no free variables. -/
theorem isSentence_initial (i a : ℕ) : (initial m i a).IsSentence :=
  freeVars_sdiff_eq_empty
    (Set.union_subset
      (Set.union_subset (freeVars_equals xName m i .x) (freeVars_zero yName m .x))
      (freeVars_unary _ .x).subset)

/-- The sentence of a bounded tiling instance has no free variables. -/
theorem isSentence_tilingSentence : (tilingSentence T m c).IsSentence := by
  refine Set.subset_empty_iff.1 (freeVars_bigAnd_subset fun φ hφ => ?_)
  rcases mem_conjuncts.1 hφ with rfl | rfl | rfl | rfl | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact (isSentence_origin m).subset
  · exact (isSentence_hasRight m).subset
  · exact (isSentence_hasAbove m).subset
  · exact isSentence_coloured.subset
  · exact (isSentence_noRight m _ _).subset
  · exact (isSentence_noAbove m _ _).subset
  · exact (isSentence_initial m _ _).subset

/-! ### The headline facts -/

/-- A sentence with unary atoms is a sentence of `FO²` without distinguished symbols. -/
theorem UnaryAtoms.mem_FO2 {φ : Formula ℕ ℕ} (h : UnaryAtoms φ) (hs : φ.IsSentence) :
    φ ∈ (FO2 ∅ : Set (Formula ℕ ℕ)) :=
  ⟨⟨hs, h.ordSyms.subset⟩, h.1⟩

/-- The sentence of a bounded tiling instance is a sentence of `FO²` without distinguished
symbols. -/
theorem tilingSentence_mem_FO2 : tilingSentence T m c ∈ (FO2 ∅ : Set (Formula ℕ ℕ)) :=
  (unaryAtoms_tilingSentence T m c).mem_FO2 (isSentence_tilingSentence T m c)

/-- The sentence of a bounded tiling instance has no constants, and its predicates are
unary. -/
theorem tilingSentence_unaryAuxiliary : (tilingSentence T m c).UnaryAuxiliary :=
  (unaryAtoms_tilingSentence T m c).unaryAuxiliary

/-- The negation of the sentence of a bounded tiling instance is a sentence of `FO²`
without distinguished symbols. -/
theorem neg_tilingSentence_mem_FO2 :
    Formula.neg (tilingSentence T m c) ∈ (FO2 ∅ : Set (Formula ℕ ℕ)) :=
  (unaryAtoms_tilingSentence T m c).neg.mem_FO2 (isSentence_tilingSentence T m c)

/-- The predicate name `0` does not occur, at any arity, in the negation of the sentence of
a bounded tiling instance. -/
theorem zero_notMem_preds_neg :
    ∀ a, ((0 : ℕ), a) ∉ (Formula.neg (tilingSentence T m c)).preds :=
  (unaryAtoms_tilingSentence T m c).neg.zero_notMem

/-- The implication from the double negation of the sentence of a bounded tiling instance to
the sentence `psiMax 0` is a sentence of `FO²` over the distinguished symbol `⪯₁`. -/
theorem invSentence_mem_FO2 :
    Formula.imp (.neg (.neg (tilingSentence T m c))) (psiMax 0) ∈
      (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) := by
  refine ⟨⟨?_, ?_⟩, (unaryAtoms_tilingSentence T m c).1, trivial, trivial⟩
  · have h : (psiMax 0 : Formula ℕ ℕ).freeVars = ∅ := by
      ext v
      cases v <;>
        simp [psiMax, Formula.freeVars, Formula.rel, Formula.le, Atom.vars, Atom.terms,
          Term.vars, Term.x, Term.y]
    change (tilingSentence T m c).freeVars ∪ (psiMax 0 : Formula ℕ ℕ).freeVars = ∅
    rw [h, isSentence_tilingSentence T m c, Set.union_empty]
  · rintro o ⟨s, t, hst⟩
    rcases hst with hst | hst
    · obtain ⟨P, v, -, hP⟩ := (unaryAtoms_tilingSentence T m c).2 _ hst
      cases hP
    · rcases hst with hst | hst
      · cases hst
      · cases hst
        rfl

end Lax238815Proofs.Tiling
