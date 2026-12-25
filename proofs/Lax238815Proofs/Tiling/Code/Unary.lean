import Lax238815Proofs.Tiling.Code.Tokens
import Lax238815Proofs.Tiling.Code.Indexed

/-!
# Formulas indexed by a number written in unary

A family `f` of formulas indexed by the natural numbers is `UnaryPoly` if the tokens of
`f m` can be computed in polynomial time from the word of `m` letters. Such families are
closed under the connectives and the quantifiers, and under the conjunction of the first
`m` members of a family (`UnaryPoly.bigAnd_range`). For `tag < 4`, the atoms
`digit (name tag) m v` form such a family (`UnaryPoly.digit`), since their index is written
in unary. Therefore all conjuncts of the sentence of a bounded tiling instance that depend on
the number of bits only (`fixedConjuncts`) are such families, and the tokens of all of them
together, each after the token of the conjunction, are computable in polynomial time from the
number of bits written in unary (`polyTime_fixedConjuncts`).
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.SentenceCodes Lax238815.BoundedTiling
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

attribute [local instance] tokenFintype

/-- The tokens of the `m`-th formula of the family `f` are computable in polynomial time from
the word of `m` letters. -/
def UnaryPoly (f : ℕ → Formula ℕ ℕ) : Prop :=
  PolyTime (fun u : List Unit => tokens (f u.length))

namespace UnaryPoly

variable {f g : ℕ → Formula ℕ ℕ}

/-- Every constant family is `UnaryPoly`. -/
theorem const (φ : Formula ℕ ℕ) : UnaryPoly (fun _ => φ) :=
  polyTime_const (tokens φ)

/-- The negations of the members of a `UnaryPoly` family form such a family. -/
theorem neg (hf : UnaryPoly f) : UnaryPoly (fun m => .neg (f m)) :=
  polyTime_cons Token.neg hf

/-- The conjunctions of the members of two `UnaryPoly` families form such a family. -/
theorem and (hf : UnaryPoly f) (hg : UnaryPoly g) : UnaryPoly (fun m => .and (f m) (g m)) :=
  polyTime_cons Token.and (polyTime_append hf hg)

/-- The disjunctions of the members of two `UnaryPoly` families form such a family. -/
theorem or (hf : UnaryPoly f) (hg : UnaryPoly g) : UnaryPoly (fun m => .or (f m) (g m)) :=
  polyTime_cons Token.or (polyTime_append hf hg)

/-- The implications between the members of two `UnaryPoly` families form such a family. -/
theorem imp (hf : UnaryPoly f) (hg : UnaryPoly g) :
    UnaryPoly (fun m => Formula.imp (f m) (g m)) :=
  hf.neg.or hg

/-- The equivalences between the members of two `UnaryPoly` families form such a family. -/
theorem iff (hf : UnaryPoly f) (hg : UnaryPoly g) :
    UnaryPoly (fun m => Formula.iff (f m) (g m)) :=
  (hf.imp hg).and (hg.imp hf)

/-- The existential quantifications of the members of a `UnaryPoly` family form such a
family. -/
theorem ex (v : Var) (hf : UnaryPoly f) : UnaryPoly (fun m => .ex v (f m)) :=
  polyTime_cons Token.ex (polyTime_cons (varToken v) hf)

/-- The universal quantifications of the members of a `UnaryPoly` family form such a
family. -/
theorem all (v : Var) (hf : UnaryPoly f) : UnaryPoly (fun m => .all v (f m)) :=
  polyTime_cons Token.all (polyTime_cons (varToken v) hf)

/-- The conjunctions of the first `m` members of a `UnaryPoly` family form such a family. -/
theorem bigAnd_range (hf : UnaryPoly f) :
    UnaryPoly (fun m => Formula.bigAnd ((List.range m).map f)) := by
  have h := polyTime_flatMap_range (polyTime_cons Token.and hf) (polyTime_id (Γ := Unit))
  refine polyTime_of_eq (polyTime_append_const h [Token.verum]) fun u => ?_
  simp [tokens_bigAnd, List.flatMap_map]

/-- For `tag < 4`, the atoms of the predicates of the family `tag`, at the variable `v`, form
a `UnaryPoly` family. -/
theorem digit (tag : ℕ) (h : tag < 4) (v : Var) : UnaryPoly (fun i => digit (name tag) i v) := by
  refine polyTime_of_eq (polyTime_const_append (atomPrefix tag)
    (polyTime_append_const (polyTime_map fun _ => Token.one) (atomSuffix v))) fun u => ?_
  simp [tokens_digit tag u.length h]

/-- The tokens of the member of a `UnaryPoly` family at the length of a word over a finite
alphabet are computable in polynomial time from the word. -/
theorem comp_length {Γ : Type} [Fintype Γ] (hf : UnaryPoly f) :
    PolyTime (fun w : List Γ => tokens (f w.length)) :=
  polyTime_of_eq (polyTime_comp (polyTime_map fun _ => ()) hf) fun w => by simp

end UnaryPoly

/-! ### The conjuncts that depend on the number of bits only -/

variable {tag : ℕ}

/-- For the names of a family `tag < 4`, the formulas `zero` form a `UnaryPoly` family in the
number of bits. -/
theorem unaryPoly_zero (h : tag < 4) (v : Var) : UnaryPoly (fun m => zero (name tag) m v) :=
  (UnaryPoly.digit tag h v).neg.bigAnd_range

/-- For the names of a family `tag < 4`, the formulas `ones` form a `UnaryPoly` family in the
number of bits. -/
theorem unaryPoly_ones (h : tag < 4) (v : Var) : UnaryPoly (fun m => ones (name tag) m v) :=
  (UnaryPoly.digit tag h v).bigAnd_range

/-- For the names of a family `tag < 4`, the formulas `same` form a `UnaryPoly` family in the
number of bits. -/
theorem unaryPoly_same (h : tag < 4) : UnaryPoly (fun m => same (name tag) m) :=
  ((UnaryPoly.digit tag h .x).iff (UnaryPoly.digit tag h .y)).bigAnd_range

/-- For the names of a family `tag < 4`, the formulas `next` form a `UnaryPoly` family in the
number of bits. -/
theorem unaryPoly_next (h : tag < 4) : UnaryPoly (fun m => next (name tag) m) :=
  (((UnaryPoly.digit tag h .y).iff (UnaryPoly.digit tag h .x).neg).iff
    (unaryPoly_ones h .x)).bigAnd_range

/-- The formulas `right` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_right : UnaryPoly right :=
  (unaryPoly_next (tag := 0) (by norm_num)).and (unaryPoly_same (tag := 1) (by norm_num))

/-- The formulas `above` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_above : UnaryPoly above :=
  (unaryPoly_next (tag := 1) (by norm_num)).and (unaryPoly_same (tag := 0) (by norm_num))

/-- The formulas `origin` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_origin : UnaryPoly origin :=
  ((unaryPoly_zero (tag := 0) (by norm_num) .x).and
    (unaryPoly_zero (tag := 1) (by norm_num) .x)).ex .x

/-- The formulas `hasRight` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_hasRight : UnaryPoly hasRight :=
  (unaryPoly_right.ex .y).all .x

/-- The formulas `hasAbove` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_hasAbove : UnaryPoly hasAbove :=
  (unaryPoly_above.ex .y).all .x

/-- The formulas `noRight` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_noRight (a b : ℕ) : UnaryPoly (fun m => noRight m a b) :=
  (((((unaryPoly_ones (tag := 0) (by norm_num) .x).neg.and unaryPoly_right).and
    (UnaryPoly.const (col a .x))).imp (UnaryPoly.const (.neg (col b .y)))).all .y).all .x

/-- The formulas `noAbove` form a `UnaryPoly` family in the number of bits. -/
theorem unaryPoly_noAbove (a b : ℕ) : UnaryPoly (fun m => noAbove m a b) :=
  (((((unaryPoly_ones (tag := 1) (by norm_num) .x).neg.and unaryPoly_above).and
    (UnaryPoly.const (col a .x))).imp (UnaryPoly.const (.neg (col b .y)))).all .y).all .x

/-- The tokens of the `m`-th members of the `UnaryPoly` families `f i`, for the indices `i` of
a list, each after the token of the conjunction, are computable in polynomial time from the
word of `m` letters. -/
theorem polyTime_flatMap_families {ι : Type} (l : List ι) (f : ι → ℕ → Formula ℕ ℕ)
    (hf : ∀ i, UnaryPoly (f i)) :
    PolyTime (fun u : List Unit =>
      (l.map fun i => f i u.length).flatMap fun φ => Token.and :: tokens φ) := by
  induction l with
  | nil => exact polyTime_const []
  | cons i l ih =>
    exact polyTime_of_eq (polyTime_append (polyTime_cons Token.and (hf i)) ih) fun u => by simp

/-- The conjuncts of the sentence of an instance that depend on the number `m` of bits only:
all conjuncts except those of the initial condition. -/
noncomputable def fixedConjuncts {k : ℕ} (T : TilingSystem (Fin k)) (m : ℕ) :
    List (Formula ℕ ℕ) :=
  [origin m, hasRight m, hasAbove m, coloured k] ++
    (forbidden T.H).map (fun p => noRight m p.1 p.2) ++
    (forbidden T.V).map (fun p => noAbove m p.1 p.2)

/-- The tokens of the conjuncts that depend on the number of bits only, each after the token
of the conjunction, are computable in polynomial time from the word of as many letters as
there are bits. -/
theorem polyTime_fixedConjuncts {k : ℕ} (T : TilingSystem (Fin k)) :
    PolyTime (fun u : List Unit =>
      (fixedConjuncts T u.length).flatMap fun φ => Token.and :: tokens φ) := by
  have h₁ : PolyTime (fun u : List Unit =>
      [origin u.length, hasRight u.length, hasAbove u.length, coloured k].flatMap
        fun φ => Token.and :: tokens φ) :=
    polyTime_of_eq (polyTime_append (polyTime_cons Token.and unaryPoly_origin)
      (polyTime_append (polyTime_cons Token.and unaryPoly_hasRight)
        (polyTime_append (polyTime_cons Token.and unaryPoly_hasAbove)
          (polyTime_cons Token.and (UnaryPoly.const (coloured k)))))) fun u => by simp
  have h₂ := polyTime_flatMap_families (forbidden T.H) (fun p m => noRight m p.1 p.2)
    fun p => unaryPoly_noRight p.1 p.2
  have h₃ := polyTime_flatMap_families (forbidden T.V) (fun p m => noAbove m p.1 p.2)
    fun p => unaryPoly_noAbove p.1 p.2
  exact polyTime_of_eq (polyTime_append (polyTime_append h₁ h₂) h₃) fun u => by
    simp [fixedConjuncts]

end Lax238815Proofs.Tiling
