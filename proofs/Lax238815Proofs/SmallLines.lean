import Mathlib.Tactic
import Lax238815.SmallLines
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.LineFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Shrinking all lines of a model

Every finite model `𝔄` of a sentence in Scott normal form over `⪯₁`, `⪯₂`, `S₂` can be rewired,
on the same domain and with the same orders and `1`-types, into a model `𝔄*` with witnessing
sets all of whose lines have at most `L` elements. The paper's proof has three parts. For one
element `a`, the witnesses across the line of `a` that lie outside the extremal sets `B_a` are
replaced, one by one, by extremal elements of the same `1`-type on the same side, which leaves
at most `|α_φ| · M` elements in each of the two sets `C_a^{δ,×}` and hence at most `L` elements
on the line. This rewiring does not enlarge the sets `C_{a'}^{δ,×}` of the other elements `a'`.
So the elements can be treated one after another.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.ProcessingLine
open Lax238815.LinesOfModel Lax238815.LineBound

/-- The paper's "the same orders and `1`-types" (statement of the lemma), for all
distinguished symbols at once, `S₂` included, as the construction must not create or destroy
`S₂`-edges: `𝔅'` interprets the distinguished symbols as `𝔅` does, and every element has the
same `1`-type in both models. -/
def SmallLines.Same {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅' : Model χ χs A) : Prop :=
  𝔅'.str.ord = 𝔅.str.ord ∧
    ∀ b, tp1 O (scott χ χs) 𝔅'.str b = tp1 O (scott χ χs) 𝔅.str b

/-- `B_a^δ`: the union of `B_a^{δ,min}` and `B_a^{δ,max}`. -/
def SmallLines.Bside {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) : Set A :=
  {b | ∃ η, b ∈ 𝔅.B a δ η}

/-- `B_a^{δ,η}(α)`: the elements of `B_a^{δ,η}` of `1`-type `α`. -/
def SmallLines.Btype {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) (η : Extreme) (α : Set (Atom ν κ)) :
    Set A :=
  {e | e ∈ 𝔅.B a δ η ∧ tp1 O (scott χ χs) 𝔅.str e = α}

/-- The element that the construction for `C_a^{δ,×}` spares: the `S₂`-successor of `a` for
`δ = ↓`, and `a` itself for `δ = ↑`. -/
def SmallLines.Spared {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) : Side → A → Prop
  | .below, d => 𝔅.str.ord (.succ 2) a d
  | .above, d => d = a

/-- The elements `d₁, …, d_r` of the construction for `C_a^{δ,×}`, for all `1`-types together:
the elements of `C_a^{δ,×}` that are neither witnesses of elements of `B_a^δ` nor spared. -/
def SmallLines.D {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) : Set A :=
  {d | d ∈ 𝔅.Ccross a δ ∧ (∀ c ∈ SmallLines.Bside 𝔅 a δ, d ∉ 𝔅.wst c) ∧
    ¬ SmallLines.Spared 𝔅 a δ d}

/-- Not in the paper: one name for "to the left of" (`η = min`) and "to the right of"
(`η = max`), so that the paper's case `v ≺₁ d` and its symmetric case `d ≺₁ v` are one text.
`b` lies strictly beyond `c` in the direction `η` of the order `⪯₁`: to the left of `c` for
`η = min`, and to the right of `c` for `η = max`. -/
def SmallLines.Beyond {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) : Extreme → A → A → Prop
  | .min, b, c => strict (𝔅.str.ord (.le 1)) b c
  | .max, b, c => strict (𝔅.str.ord (.le 1)) c b

/-- `e` and `v` lie on the same side of `d` in the order `le`, as in the paper's "on the same
side of d as v in both orders" before the lemma; the proof says "both lie to the left of and
below d". -/
def SmallLines.SameSide {A : Type} (le : A → A → Prop) (d v e : A) : Prop :=
  (le d e ↔ le d v) ∧ (le e d ↔ le v d)

/-- The operation that gives `(d, e)` the `2`-type of `(d, v)` is legal: `e` and `v` have the
same `1`-type, they lie on the same side of `d` in `⪯₁` and in `⪯₂`, and neither is close
to `d`. -/
def SmallLines.Legal {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (d v e : A) : Prop :=
  tp1 O (scott χ χs) 𝔅.str e = tp1 O (scott χ χs) 𝔅.str v ∧
    (SmallLines.SameSide (𝔅.str.ord (.le 1)) d v e ∧
      SmallLines.SameSide (𝔅.str.ord (.le 2)) d v e) ∧
    (¬ Close O 𝔅.str d e ∧ ¬ Close O 𝔅.str d v)

/-- What the paper's construction for `C_a^{δ,×}` ("Doing so for all d_j and all their
witnesses …") produces; the paper does not name it. `𝔅'` arises from `𝔅` by the construction
for `C_a^{δ,×}`: the orders and `1`-types are the same; every `d_j` has all its witnesses on
the side `δ` of the line of `a` in `B_a`, and keeps its witnesses on the other side; and all
other elements keep their witnesses. -/
def SmallLines.RewiredAt {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅' : Model χ χs A) (a : A) (δ : Side) : Prop :=
  SmallLines.Same 𝔅 𝔅' ∧
    (∀ d ∈ SmallLines.D 𝔅 a δ, 𝔅'.wst d ∩ 𝔅.side a δ ⊆ 𝔅.Ball a ∧
      𝔅'.wst d \ 𝔅.side a δ = 𝔅.wst d \ 𝔅.side a δ) ∧
    ∀ d, d ∉ SmallLines.D 𝔅 a δ → 𝔅'.wst d = 𝔅.wst d

/-- Not in the paper: one name for `a' ≺₂ a` and for the symmetric case `a ≺₂ a'`. The line
of `a'` lies on the side `δ` of the line of `a`: `a' ≺₂ a` for `δ = ↓`, and `a ≺₂ a'` for
`δ = ↑`. -/
def SmallLines.Far {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a a' : A) : Side → Prop
  | .below => strict (𝔅.str.ord (.le 2)) a' a
  | .above => strict (𝔅.str.ord (.le 2)) a a'

/-- Not in the paper: having the same orders and `1`-types is transitive.

Paper uses: none -/
theorem SmallLines.same_trans {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} {𝔅 𝔅' 𝔅'' : Model χ χs A}
    (h : SmallLines.Same 𝔅 𝔅') (h' : SmallLines.Same 𝔅' 𝔅'') : SmallLines.Same 𝔅 𝔅'' := by
  exact ⟨h'.1.trans h.1, fun b => (h'.2 b).trans (h.2 b)⟩

/-- Not in the paper: every element lies on exactly one side of a line.

Paper uses: none -/
theorem SmallLines.mem_side_opp {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔅 : Model χ χs A) (a x : A) (δ : Side) :
    x ∈ 𝔅.side a (opp δ) ↔ x ∉ 𝔅.side a δ := by
  cases δ <;> simp [Model.side, opp]

/-- `⪯₁` is a linear order. -/
theorem SmallLines.le1 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) : IsLinOrd (𝔅.str.ord (.le 1)) :=
  𝔅.ordered.1 1 (by simp [O])

/-- Two distinct elements are strictly comparable in a linear order. -/
theorem SmallLines.strict_or {A : Type} {le : A → A → Prop} (h : IsLinOrd le) {b c : A}
    (hne : b ≠ c) : strict le b c ∨ strict le c b := by
  rcases h.total b c with hbc | hcb
  · exact Or.inl ⟨hbc, fun hcb => hne (h.antisymm b c hbc hcb)⟩
  · exact Or.inr ⟨hcb, fun hbc => hne (h.antisymm b c hbc hcb)⟩

/-- In a linear order, `¬ b ⪯ c` gives `c ≺ b`. -/
theorem SmallLines.strict_of_not_le {A : Type} {le : A → A → Prop} (h : IsLinOrd le) {b c : A}
    (hn : ¬ le b c) : strict le c b :=
  ⟨(h.total b c).resolve_left hn, hn⟩

/-- The sides of a line depend only on the orders. -/
theorem SmallLines.side_eq {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} {𝔅 𝔅' : Model χ χs A} (h : SmallLines.Same 𝔅 𝔅') : 𝔅'.side = 𝔅.side := by
  funext a δ
  cases δ <;> simp [Model.side, h.1]

/-- The sets `B_a^{δ,η}` depend only on the orders and the `1`-types. -/
theorem SmallLines.B_eq {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} {𝔅 𝔅' : Model χ χs A} (h : SmallLines.Same 𝔅 𝔅') : 𝔅'.B = 𝔅.B := by
  funext a δ η
  simp only [Model.B, Model.ofType, SmallLines.side_eq h, h.1, h.2]

/-- The sets `B_a` depend only on the sets `B_a^{δ,η}`. -/
theorem SmallLines.Ball_eq_of_B {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} {𝔅 𝔅' : Model χ χs A}
    (hB : ∀ a δ η, 𝔅'.B a δ η = 𝔅.B a δ η) (a : A) : 𝔅'.Ball a = 𝔅.Ball a := by
  simp only [Model.Ball, hB]

/-- The sets `B_a` depend only on the orders and the `1`-types. -/
theorem SmallLines.Ball_eq {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} {𝔅 𝔅' : Model χ χs A} (h : SmallLines.Same 𝔅 𝔅') (a : A) :
    𝔅'.Ball a = 𝔅.Ball a :=
  SmallLines.Ball_eq_of_B (fun a δ η => by rw [SmallLines.B_eq h]) a

/-- Membership in `C_a^{δ,×}` of a model with the same orders and sets `B`, in terms of the
sides and the set `B_a` of the other model. -/
theorem SmallLines.ccross_iff {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} {𝔅 𝔅' : Model χ χs A} (h : SmallLines.Same 𝔅 𝔅')
    (hB : ∀ a δ η, 𝔅'.B a δ η = 𝔅.B a δ η) (a d : A) (δ : Side) :
    d ∈ 𝔅'.Ccross a δ ↔
      d ∈ 𝔅.side a (opp δ) ∧ (𝔅'.wst d ∩ (𝔅.side a δ \ 𝔅.Ball a)).Nonempty := by
  unfold Model.Ccross
  rw [SmallLines.side_eq h, SmallLines.Ball_eq_of_B hB]
  rfl

/-- An element of `B_a^{δ,η}` lies on the side `δ` of the line of `a`. -/
theorem SmallLines.B_side {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) (η : Extreme) {b : A}
    (hb : b ∈ 𝔅.B a δ η) : b ∈ 𝔅.side a δ := by
  obtain ⟨α, _, hb⟩ := hb
  cases η <;> exact hb.1.1

/-- An element of `B_a^{δ,η}` lies in `B_a`. -/
theorem SmallLines.B_Ball {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) (η : Extreme) {b : A}
    (hb : b ∈ 𝔅.B a δ η) : b ∈ 𝔅.Ball a :=
  ⟨δ, η, hb⟩

/-- An element lies on one side of a line only. -/
theorem SmallLines.side_cases {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a x : A) (δ δ' : Side) (h : x ∈ 𝔅.side a δ)
    (h' : x ∈ 𝔅.side a δ') : δ = δ' := by
  cases δ <;> cases δ' <;> simp_all [Model.side]

/-- A structure satisfies the sentence in Scott normal form iff `χ` holds at all pairs and
every element has, for every `χᵢ`, a witness other than itself. -/
theorem SmallLines.models_scott_iff {ν κ A : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (𝔖 : Struct ν κ A) :
    𝔖.Models (scott χ χs) ↔
      (∀ p q, 𝔖.Sat (asg p q) χ) ∧ ∀ i p, ∃ q, p ≠ q ∧ 𝔖.Sat (asg p q) (χs i) := by
  constructor
  · intro h
    have hsc := fun p => (FormulaFacts.sat_scott 𝔖 (asg p p) χ χs).1 (h _)
    refine ⟨fun p q => (hsc p).1 p q, fun i p => ?_⟩
    obtain ⟨q, hne, hq⟩ := (hsc p).2 i p
    exact ⟨q, hne.symm, hq⟩
  · rintro ⟨h1, h2⟩ g
    refine (FormulaFacts.sat_scott 𝔖 g χ χs).2 ⟨h1, fun i p => ?_⟩
    obtain ⟨q, hne, hq⟩ := h2 i p
    exact ⟨q, hne.symm, hq⟩

/-- In a sentence without constants, every term of every atom is a variable. -/
theorem SmallLines.terms_var {ν κ : Type} {φ : Formula ν κ} (hc : φ.consts = ∅)
    {a : Atom ν κ} (ha : a ∈ φ.atoms) : ∀ t ∈ a.terms, ∃ u, t = Term.var u := by
  intro t ht
  cases t with
  | var u => exact ⟨u, rfl⟩
  | const c =>
    have hmem : c ∈ φ.consts := ⟨a, ha, Term.const c, ht, rfl⟩
    rw [hc] at hmem
    exact hmem.elim

/-- The structure in which the pair `(d, e)` is given the `2`-type of `(d, v)`: the binary
relations at `(d, e)` and `(e, d)` are those of `(d, v)` and `(v, d)`. -/
def SmallLines.retype {ν κ A : Type} (𝔖 : Struct ν κ A) (d v e : A) : Struct ν κ A where
  rel := fun P l => (l = [d, e] ∧ 𝔖.rel P [d, v]) ∨ (l = [e, d] ∧ 𝔖.rel P [v, d]) ∨
    (l ≠ [d, e] ∧ l ≠ [e, d] ∧ 𝔖.rel P l)
  const := 𝔖.const
  ord := 𝔖.ord

/-- The relations of the retyped structure at the pair `(d, e)`. -/
theorem SmallLines.retype_rel_de {ν κ A : Type} (𝔖 : Struct ν κ A) {d v e : A} (hde : d ≠ e)
    (P : ν) : (SmallLines.retype 𝔖 d v e).rel P [d, e] ↔ 𝔖.rel P [d, v] := by
  simp [SmallLines.retype, hde]

/-- The relations of the retyped structure at the pair `(e, d)`. -/
theorem SmallLines.retype_rel_ed {ν κ A : Type} (𝔖 : Struct ν κ A) {d v e : A} (hde : d ≠ e)
    (P : ν) : (SmallLines.retype 𝔖 d v e).rel P [e, d] ↔ 𝔖.rel P [v, d] := by
  simp [SmallLines.retype, hde, Ne.symm hde]

/-- The relations of the retyped structure elsewhere. -/
theorem SmallLines.retype_rel_other {ν κ A : Type} (𝔖 : Struct ν κ A) {d v e : A} (P : ν)
    {l : List A} (h1 : l ≠ [d, e]) (h2 : l ≠ [e, d]) :
    (SmallLines.retype 𝔖 d v e).rel P l ↔ 𝔖.rel P l := by
  simp [SmallLines.retype, h1, h2]

/-- The value of a term in the retyped structure. -/
theorem SmallLines.retype_val {ν κ A : Type} (𝔖 : Struct ν κ A) (d v e : A) (g : Var → A)
    (t : Term κ) : (SmallLines.retype 𝔖 d v e).val g t = 𝔖.val g t := by
  cases t <;> rfl

/-- An atom without constants has only variables as terms. -/
theorem SmallLines.terms_var' {ν κ : Type} {a : Atom ν κ} (h : ∀ c, c ∉ a.consts) :
    ∀ t ∈ a.terms, ∃ u, t = Term.var u := by
  intro t ht
  cases t with
  | var u => exact ⟨u, rfl⟩
  | const c => exact (h c ⟨Term.const c, ht, rfl⟩).elim

/-- Atoms at the retyped pair: if the assignment `g'` takes its values among `d` and `e`, and
`g` is `g'` with `v` in place of `e`, then an atom holds in the retyped structure under `g'`
iff it holds in the old structure under `g`, provided that `e` and `v` relate to `d` and to
themselves in the same way. -/
theorem SmallLines.retype_atom_pair {ν κ A : Type} (𝔖 : Struct ν κ A) {d v e : A}
    (hne : d ≠ e) (hdv : d ≠ v) (g g' : Var → A)
    (hg : ∀ u, (g' u = d ∧ g u = d) ∨ (g' u = e ∧ g u = v))
    (a : Atom ν κ) (hvar : ∀ t ∈ a.terms, ∃ u, t = Term.var u)
    (hord : ∀ o s t, a = Atom.ord o s t → (𝔖.ord o d e ↔ 𝔖.ord o d v) ∧
      (𝔖.ord o e d ↔ 𝔖.ord o v d) ∧ (𝔖.ord o e e ↔ 𝔖.ord o v v))
    (hrel : ∀ P ts, a = Atom.rel P ts →
      (ts.length = 1 ∧ (𝔖.rel P [e] ↔ 𝔖.rel P [v])) ∨
      (ts.length = 2 ∧ (𝔖.rel P [e, e] ↔ 𝔖.rel P [v, v]))) :
    (SmallLines.retype 𝔖 d v e).HoldsAtom g' a ↔ 𝔖.HoldsAtom g a := by
  cases a with
  | eq s t =>
    obtain ⟨u1, rfl⟩ := hvar s (by simp [Atom.terms])
    obtain ⟨u2, rfl⟩ := hvar t (by simp [Atom.terms])
    show g' u1 = g' u2 ↔ g u1 = g u2
    rcases hg u1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hg u2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      simp [h1, h1', h2, h2', hne, hdv, Ne.symm hne, Ne.symm hdv]
  | ord o s t =>
    obtain ⟨u1, rfl⟩ := hvar s (by simp [Atom.terms])
    obtain ⟨u2, rfl⟩ := hvar t (by simp [Atom.terms])
    obtain ⟨h_de, h_ed, h_ee⟩ := hord o _ _ rfl
    show 𝔖.ord o (g' u1) (g' u2) ↔ 𝔖.ord o (g u1) (g u2)
    rcases hg u1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hg u2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1, h1', h2, h2']
    · exact h_de
    · exact h_ed
    · exact h_ee
  | rel P ts =>
    show (SmallLines.retype 𝔖 d v e).rel P (ts.map ((SmallLines.retype 𝔖 d v e).val g')) ↔
      𝔖.rel P (ts.map (𝔖.val g))
    have hval : ∀ u, (SmallLines.retype 𝔖 d v e).val g' (Term.var u) = g' u := fun _ => rfl
    have hval' : ∀ u, 𝔖.val g (Term.var u) = g u := fun _ => rfl
    rcases hrel P ts rfl with ⟨hlen, hun⟩ | ⟨hlen, hbin⟩
    · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hlen
      obtain ⟨u, rfl⟩ := hvar t (by simp [Atom.terms])
      simp only [List.map_cons, List.map_nil, hval, hval']
      rw [SmallLines.retype_rel_other 𝔖 P (by simp) (by simp)]
      rcases hg u with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rw [h1, h1']
      exact hun
    · obtain ⟨t1, t2, rfl⟩ := List.length_eq_two.1 hlen
      obtain ⟨u1, rfl⟩ := hvar t1 (by simp [Atom.terms])
      obtain ⟨u2, rfl⟩ := hvar t2 (by simp [Atom.terms])
      simp only [List.map_cons, List.map_nil, hval, hval']
      rcases hg u1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hg u2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        rw [h1, h1', h2, h2']
      · exact SmallLines.retype_rel_other 𝔖 P (by simp [hne]) (by simp [hne])
      · exact SmallLines.retype_rel_de 𝔖 hne P
      · exact SmallLines.retype_rel_ed 𝔖 hne P
      · rw [SmallLines.retype_rel_other 𝔖 P (by simp [Ne.symm hne]) (by simp [Ne.symm hne])]
        exact hbin

/-- Atoms away from the retyped pair: under an assignment other than `(d, e)` and `(e, d)`, an
atom without constants holds in the retyped structure iff it holds in the old one. -/
theorem SmallLines.retype_atom_other {ν κ A : Type} (𝔖 : Struct ν κ A) {d v e : A}
    (hne : d ≠ e) (g : Var → A) (hg1 : ¬ (g Var.x = d ∧ g Var.y = e))
    (hg2 : ¬ (g Var.x = e ∧ g Var.y = d)) (a : Atom ν κ)
    (hvar : ∀ t ∈ a.terms, ∃ u, t = Term.var u) :
    (SmallLines.retype 𝔖 d v e).HoldsAtom g a ↔ 𝔖.HoldsAtom g a := by
  have hpair : ∀ p q : A, ∀ ts : List (Term κ), (∀ t ∈ ts, ∃ u, t = Term.var u) →
      ¬ (g Var.x = p ∧ g Var.y = q) → ¬ (g Var.x = q ∧ g Var.y = p) → p ≠ q →
      ts.map (𝔖.val g) ≠ [p, q] := by
    intro p q ts hts h1 h2 hpq h
    rcases ts with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, ts⟩⟩⟩ <;> simp at h
    obtain ⟨u1, rfl⟩ := hts t1 (by simp)
    obtain ⟨u2, rfl⟩ := hts t2 (by simp)
    have h' : g u1 = p ∧ g u2 = q := h
    cases u1 <;> cases u2
    · exact hpq (h'.1.symm.trans h'.2)
    · exact h1 h'
    · exact h2 ⟨h'.2, h'.1⟩
    · exact hpq (h'.1.symm.trans h'.2)
  cases a with
  | eq s t =>
    show (SmallLines.retype 𝔖 d v e).val g s = (SmallLines.retype 𝔖 d v e).val g t ↔ _
    rw [SmallLines.retype_val, SmallLines.retype_val]
    exact Iff.rfl
  | ord o s t =>
    show 𝔖.ord o ((SmallLines.retype 𝔖 d v e).val g s) ((SmallLines.retype 𝔖 d v e).val g t) ↔ _
    rw [SmallLines.retype_val, SmallLines.retype_val]
    exact Iff.rfl
  | rel P ts =>
    show (SmallLines.retype 𝔖 d v e).rel P (ts.map ((SmallLines.retype 𝔖 d v e).val g)) ↔
      𝔖.rel P (ts.map (𝔖.val g))
    have hmap : ts.map ((SmallLines.retype 𝔖 d v e).val g) = ts.map (𝔖.val g) :=
      List.map_congr_left fun t _ => SmallLines.retype_val 𝔖 d v e g t
    rw [hmap]
    exact SmallLines.retype_rel_other 𝔖 P (hpair d e ts hvar hg1 hg2 hne)
      (hpair e d ts hvar hg2 hg1 (Ne.symm hne))

/-- The shape of the atoms of a sentence in Scott normal form: their terms are variables,
their distinguished symbols are in `O`, and their predicates have arity `1` or `2`. -/
theorem SmallLines.atom_shape {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) {a : Atom ν κ}
    (ha : a ∈ (scott χ χs).atoms) :
    (∀ t ∈ a.terms, ∃ u, t = Term.var u) ∧ (∀ o s t, a = Atom.ord o s t → o ∈ O) ∧
      (∀ P ts, a = Atom.rel P ts →
        (P, ts.length) ∈ (scott χ χs).preds ∧ (ts.length = 1 ∨ ts.length = 2)) := by
  refine ⟨SmallLines.terms_var hφ.2.2.2.1 ha, ?_, ?_⟩
  · rintro o s t rfl
    exact hφ.2.2.1.1.2 ⟨s, t, ha⟩
  · rintro P ts rfl
    have hp : (P, ts.length) ∈ (scott χ χs).preds := ⟨ts, ha, rfl⟩
    exact ⟨hp, hφ.2.2.2.2 _ hp⟩

/-- Elements of the same `1`-type satisfy the same atoms in `x` over the signature. -/
theorem SmallLines.tp1_holds {ν κ A : Type} {φ : Formula ν κ} {𝔖 : Struct ν κ A} {e v : A}
    (h : tp1 O φ 𝔖 e = tp1 O φ 𝔖 v) {α : Atom ν κ} (hα : α ∈ sigAtoms O φ {Var.x}) :
    𝔖.HoldsAtom (asg e e) α ↔ 𝔖.HoldsAtom (asg v v) α := by
  have h' := Set.ext_iff.1 h α
  simp only [tp1, Set.mem_ofPred_eq, hα, true_and] at h'
  exact h'

/-- Satisfaction of a quantifier-free formula of the sentence in the retyped structure: at
`(d, e)` it is that of `(d, v)` before, at `(e, d)` that of `(v, d)`, and at every other pair
it has not changed. -/
theorem SmallLines.retype_sat {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (hφ : IsNormalForm O χ χs) (𝔅 : Model χ χs A) {d v e : A}
    (hlegal : SmallLines.Legal 𝔅 d v e) (hne : d ≠ e) (hdv : d ≠ v) (ψ : Formula ν κ)
    (hq : ψ.QuantifierFree) (hψ : ψ.atoms ⊆ (scott χ χs).atoms) :
    ((SmallLines.retype 𝔅.str d v e).Sat (asg d e) ψ ↔ 𝔅.str.Sat (asg d v) ψ) ∧
    ((SmallLines.retype 𝔅.str d v e).Sat (asg e d) ψ ↔ 𝔅.str.Sat (asg v d) ψ) ∧
    ∀ p q, ¬ (p = d ∧ q = e) → ¬ (p = e ∧ q = d) →
      ((SmallLines.retype 𝔅.str d v e).Sat (asg p q) ψ ↔ 𝔅.str.Sat (asg p q) ψ) := by
  have hatom : ∀ a ∈ ψ.atoms, ∀ g g' : Var → A,
      (∀ u, (g' u = d ∧ g u = d) ∨ (g' u = e ∧ g u = v)) →
      ((SmallLines.retype 𝔅.str d v e).HoldsAtom g' a ↔ 𝔅.str.HoldsAtom g a) := by
    intro a ha g g' hg
    obtain ⟨hvar, hordO, hrelP⟩ := SmallLines.atom_shape hφ (hψ ha)
    refine SmallLines.retype_atom_pair _ hne hdv g g' hg a hvar ?_ ?_
    · rintro o s t rfl
      have ho := hordO o s t rfl
      have hee : 𝔅.str.ord o e e ↔ 𝔅.str.ord o v v :=
        SmallLines.tp1_holds hlegal.1 (α := Atom.ord o Term.x Term.x)
          ⟨ho, by simp [Atom.consts, Atom.terms, Term.x, Term.consts],
            by simp [Atom.vars, Atom.terms, Term.x, Term.vars]⟩
      have hce : ¬ (𝔅.str.ord (.succ 2) d e ∨ 𝔅.str.ord (.succ 2) e d) := fun h =>
        hlegal.2.2.1 ⟨hne, 2, by simp [O], h⟩
      have hcv : ¬ (𝔅.str.ord (.succ 2) d v ∨ 𝔅.str.ord (.succ 2) v d) := fun h =>
        hlegal.2.2.2 ⟨hdv, 2, by simp [O], h⟩
      simp only [O, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
      rcases ho with rfl | rfl | rfl
      · exact ⟨hlegal.2.1.1.1, hlegal.2.1.1.2, hee⟩
      · exact ⟨hlegal.2.1.2.1, hlegal.2.1.2.2, hee⟩
      · exact ⟨iff_of_false (fun h => hce (Or.inl h)) (fun h => hcv (Or.inl h)),
          iff_of_false (fun h => hce (Or.inr h)) (fun h => hcv (Or.inr h)), hee⟩
    · rintro P ts rfl
      obtain ⟨hp, hlen⟩ := hrelP P ts rfl
      rcases hlen with h1 | h2
      · refine Or.inl ⟨h1, SmallLines.tp1_holds hlegal.1 (α := Atom.rel P [Term.x]) ⟨?_, ?_, ?_⟩⟩
        · rw [h1] at hp
          exact hp
        · simp [Atom.consts, Atom.terms, Term.x, Term.consts]
        · simp [Atom.vars, Atom.terms, Term.x, Term.vars]
      · refine Or.inr ⟨h2, SmallLines.tp1_holds hlegal.1 (α := Atom.rel P [Term.x, Term.x])
          ⟨?_, ?_, ?_⟩⟩
        · rw [h2] at hp
          exact hp
        · simp [Atom.consts, Atom.terms, Term.x, Term.consts]
        · simp [Atom.vars, Atom.terms, Term.x, Term.vars]
  refine ⟨?_, ?_, ?_⟩
  · refine FormulaFacts.qf_sat_congr _ _ _ _ ψ hq fun a ha => hatom a ha _ _ ?_
    intro u
    cases u
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine FormulaFacts.qf_sat_congr _ _ _ _ ψ hq fun a ha => hatom a ha _ _ ?_
    intro u
    cases u
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · intro p q h1 h2
    refine FormulaFacts.qf_sat_congr _ _ _ _ ψ hq fun a ha => ?_
    exact SmallLines.retype_atom_other 𝔅.str hne (asg p q) h1 h2 a
      (SmallLines.atom_shape hφ (hψ ha)).1

/-- The pairs still to be rewired in the construction for `C_a^{δ,×}` started from `𝔅`: an
element `d_j` of `𝔅` with a witness, in the current model `ℭ`, on the side `δ` of the line of
`a` outside `B_a`. -/
def SmallLines.badPairs {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) (ℭ : Model χ χs A) : Set (A × A) :=
  {p | p.1 ∈ SmallLines.D 𝔅 a δ ∧ p.2 ∈ ℭ.wst p.1 ∧ p.2 ∈ 𝔅.side a δ ∧ p.2 ∉ 𝔅.Ball a}

/-- The construction for `C_a^{δ,×}`, by induction on the number of pairs still to be
rewired. -/
theorem SmallLines.rewire_all {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅 : Model χ χs A) (a : A) (δ : Side)
    (hstep : ∀ ℭ : Model χ χs A, ∀ d ∈ SmallLines.D ℭ a δ, ∀ v ∈ ℭ.wst d, v ∈ ℭ.side a δ →
      v ∈ ℭ.Ball a ∨ ∃ ℭ' : Model χ χs A, ∃ e ∈ SmallLines.Bside ℭ a δ,
        SmallLines.Same ℭ ℭ' ∧ ℭ'.wst d = insert e (ℭ.wst d \ {v}) ∧
          ∀ b, b ≠ d → ℭ'.wst b = ℭ.wst b) :
    ∀ n : ℕ, ∀ ℭ : Model χ χs A, SmallLines.Same 𝔅 ℭ →
      (∀ d ∈ SmallLines.D 𝔅 a δ, ℭ.wst d \ 𝔅.side a δ = 𝔅.wst d \ 𝔅.side a δ) →
      (∀ d, d ∉ SmallLines.D 𝔅 a δ → ℭ.wst d = 𝔅.wst d) →
      (SmallLines.badPairs 𝔅 a δ ℭ).ncard = n →
      ∃ 𝔅' : Model χ χs A, SmallLines.RewiredAt 𝔅 𝔅' a δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ℭ hsame hkeep hother hn
    by_cases hempty : SmallLines.badPairs 𝔅 a δ ℭ = ∅
    · refine ⟨ℭ, hsame, fun d hd => ⟨?_, hkeep d hd⟩, hother⟩
      rintro v ⟨hv, hvs⟩
      by_contra hvB
      have hmem : (d, v) ∈ SmallLines.badPairs 𝔅 a δ ℭ := ⟨hd, hv, hvs, hvB⟩
      rw [hempty] at hmem
      exact hmem
    · obtain ⟨⟨d, v⟩, hd, hv, hvs, hvB⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hd : d ∈ SmallLines.D 𝔅 a δ := hd
      have hv : v ∈ ℭ.wst d := hv
      have hvs : v ∈ 𝔅.side a δ := hvs
      have hvB : v ∉ 𝔅.Ball a := hvB
      have hBeq : ∀ a δ η, ℭ.B a δ η = 𝔅.B a δ η := fun a δ η => by
        rw [SmallLines.B_eq hsame]
      have hdℭ : d ∈ SmallLines.D ℭ a δ := by
        refine ⟨(SmallLines.ccross_iff hsame hBeq a d δ).2 ⟨hd.1.1, v, hv, hvs, hvB⟩, ?_, ?_⟩
        · rintro c ⟨η, hc⟩ hdc
          rw [hBeq] at hc
          have hcD : c ∉ SmallLines.D 𝔅 a δ := fun hcD =>
            (SmallLines.mem_side_opp 𝔅 a c δ).1 hcD.1.1 (SmallLines.B_side 𝔅 a δ η hc)
          rw [hother c hcD] at hdc
          exact hd.2.1 c ⟨η, hc⟩ hdc
        · intro hsp
          apply hd.2.2
          cases δ
          · have hsp' : ℭ.str.ord (.succ 2) a d := hsp
            rw [hsame.1] at hsp'
            exact hsp'
          · exact hsp
      have hvsℭ : v ∈ ℭ.side a δ := by
        rw [SmallLines.side_eq hsame]
        exact hvs
      rcases hstep ℭ d hdℭ v hv hvsℭ with hB | ⟨ℭ', e, he, hsame', hwd, hwo⟩
      · rw [SmallLines.Ball_eq hsame] at hB
        exact absurd hB hvB
      · obtain ⟨η, he⟩ := he
        rw [hBeq] at he
        have hes : e ∈ 𝔅.side a δ := SmallLines.B_side 𝔅 a δ η he
        have heB : e ∈ 𝔅.Ball a := SmallLines.B_Ball 𝔅 a δ η he
        have hsub : SmallLines.badPairs 𝔅 a δ ℭ' ⊆ SmallLines.badPairs 𝔅 a δ ℭ \ {(d, v)} := by
          rintro ⟨d', v'⟩ ⟨hd', hv', hvs', hvB'⟩
          have hv' : v' ∈ ℭ'.wst d' := hv'
          have hvB' : v' ∉ 𝔅.Ball a := hvB'
          by_cases hdd : d' = d
          · rw [hdd, hwd] at hv'
            rcases hv' with h | ⟨hv', hne⟩
            · rw [h] at hvB'
              exact absurd heB hvB'
            · refine ⟨⟨hd', ?_, hvs', hvB'⟩, fun h => hne (congrArg Prod.snd h)⟩
              rw [hdd]
              exact hv'
          · rw [hwo d' hdd] at hv'
            exact ⟨⟨hd', hv', hvs', hvB'⟩, fun h => hdd (congrArg Prod.fst h)⟩
        have hlt : (SmallLines.badPairs 𝔅 a δ ℭ').ncard < n := by
          rw [← hn]
          refine lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) ?_
          exact Set.ncard_sdiff_singleton_lt_of_mem ⟨hd, hv, hvs, hvB⟩ (Set.toFinite _)
        refine ih _ hlt ℭ' (SmallLines.same_trans hsame hsame') ?_ ?_ rfl
        · intro d' hd'
          by_cases hdd : d' = d
          · rw [hdd, hwd, ← hkeep d hd]
            ext x
            constructor
            · rintro ⟨hx | ⟨hx, _⟩, hxs⟩
              · rw [hx] at hxs
                exact absurd hes hxs
              · exact ⟨hx, hxs⟩
            · rintro ⟨hx, hxs⟩
              exact ⟨Or.inr ⟨hx, fun h => hxs (h ▸ hvs)⟩, hxs⟩
          · rw [hwo d' hdd]
            exact hkeep d' hd'
        · intro d' hd'
          have hdd : d' ≠ d := fun h => hd' (h ▸ hd)
          rw [hwo d' hdd]
          exact hother d' hd'

/-- The `k` first elements of a finite set in a strict linear order `R`: there are at most `k`
of them, and if some element `v` of the set is not among them, there are exactly `k`, all
before `v`. -/
theorem SmallLines.rank_facts {U : Type} [Finite U] (R : U → U → Prop) (hirr : ∀ a, ¬ R a a)
    (htr : ∀ a b c, R a b → R b c → R a c) (htot : ∀ a b, a ≠ b → R a b ∨ R b a)
    (X : Set U) (k : ℕ) :
    {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}.ncard ≤ k ∧
      ∀ v ∈ X, ¬ {c | c ∈ X ∧ R c v}.ncard < k →
        {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}.ncard = k ∧
          ∀ e ∈ {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}, R e v := by
  classical
  have hmono : ∀ b b', R b b' → b ∈ X →
      {c | c ∈ X ∧ R c b}.ncard < {c | c ∈ X ∧ R c b'}.ncard := by
    intro b b' hbb' hb
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun c hc => ⟨hc.1, htr c b b' hc.2 hbb'⟩, fun hsub => ?_⟩
    exact hirr b (hsub ⟨hb, hbb'⟩).2
  have hinj : Set.InjOn (fun b => {c | c ∈ X ∧ R c b}.ncard) X := by
    intro b hb b' hb' h
    by_contra hne
    rcases htot b b' hne with h1 | h1
    · exact absurd h (ne_of_lt (hmono b b' h1 hb))
    · exact absurd h.symm (ne_of_lt (hmono b' b h1 hb'))
  have hle : {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}.ncard ≤ k := by
    have h := Set.ncard_le_ncard_of_injOn (s := {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k})
      (t := (↑(Finset.range k) : Set ℕ)) (fun b => {c | c ∈ X ∧ R c b}.ncard)
      (fun b hb => by simpa using hb.2) (hinj.mono fun b hb => hb.1) (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at h
  refine ⟨hle, fun v hv hvk => ?_⟩
  have hvk' : k ≤ {c | c ∈ X ∧ R c v}.ncard := not_lt.mp hvk
  have hbefore : ∀ e ∈ {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}, R e v := by
    rintro e ⟨-, hek⟩
    by_contra hRe
    have hne : e ≠ v := fun h => by
      rw [h] at hek
      exact hvk hek
    rcases htot e v hne with h1 | h1
    · exact hRe h1
    · have h2 := hmono v e h1 hv
      exact absurd (lt_of_le_of_lt hvk' (lt_trans h2 hek)) (lt_irrefl _)
  refine ⟨le_antisymm hle ?_, hbefore⟩
  have himg : (fun b => {c | c ∈ X ∧ R c b}.ncard) '' X = ↑(Finset.range X.ncard) := by
    apply Set.eq_of_subset_of_ncard_le _ _ (Finset.finite_toSet _)
    · rintro _ ⟨b, hb, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      exact ⟨fun c hc => hc.1, fun hsub => hirr b (hsub hb).2⟩
    · rw [Set.ncard_coe_finset, Finset.card_range, hinj.ncard_image]
  have hrv : {c | c ∈ X ∧ R c v}.ncard < X.ncard := by
    have h : {c | c ∈ X ∧ R c v}.ncard ∈ (fun b => {c | c ∈ X ∧ R c b}.ncard) '' X :=
      ⟨v, hv, rfl⟩
    rw [himg] at h
    simpa using h
  have hsub : (↑(Finset.range k) : Set ℕ) ⊆
      (fun b => {c | c ∈ X ∧ R c b}.ncard) ''
        {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k} := by
    intro j hj
    have hj' : j < k := by simpa using hj
    have h : j ∈ (fun b => {c | c ∈ X ∧ R c b}.ncard) '' X := by
      rw [himg]
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨b, ⟨hb, hj'⟩, rfl⟩
  calc k = (↑(Finset.range k) : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_range]
    _ ≤ ((fun b => {c | c ∈ X ∧ R c b}.ncard) ''
          {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ {b | b ∈ X ∧ {c | c ∈ X ∧ R c b}.ncard < k}.ncard :=
        Set.ncard_image_le (Set.toFinite _)

/-- There are at most `k` extremal elements. -/
theorem SmallLines.extremal_card_le {U : Type} [Finite U] {le : U → U → Prop}
    (h : IsLinOrd le) (k : ℕ) (η : Extreme) (X : Set U) : (extremal le k η X).ncard ≤ k := by
  cases η
  · exact (SmallLines.rank_facts (fun c b => strict le c b) (fun _ ha => ha.2 ha.1)
      (fun _ _ _ hab hbc => FormulaFacts.strict_trans h hab hbc)
      (fun _ _ hab => SmallLines.strict_or h hab) X k).1
  · exact (SmallLines.rank_facts (fun c b => strict le b c) (fun _ ha => ha.2 ha.1)
      (fun _ _ _ hab hbc => FormulaFacts.strict_trans h hbc hab)
      (fun _ _ hab => (SmallLines.strict_or h hab).symm) X k).1

/-- If an element `v` of the set is not among the `k` leftmost ones, then there are exactly
`k` of these, all strictly to the left of `v`. -/
theorem SmallLines.extremal_min_of_not_mem {U : Type} [Finite U] {le : U → U → Prop}
    (h : IsLinOrd le) (k : ℕ) (X : Set U) {v : U} (hv : v ∈ X)
    (hn : v ∉ extremal le k .min X) :
    (extremal le k .min X).ncard = k ∧ ∀ e ∈ extremal le k .min X, strict le e v :=
  (SmallLines.rank_facts (fun c b => strict le c b) (fun _ ha => ha.2 ha.1)
    (fun _ _ _ hab hbc => FormulaFacts.strict_trans h hab hbc)
    (fun _ _ hab => SmallLines.strict_or h hab) X k).2 v hv fun hlt => hn ⟨hv, hlt⟩

/-- If an element `v` of the set is not among the `k` rightmost ones, then there are exactly
`k` of these, all strictly to the right of `v`. -/
theorem SmallLines.extremal_max_of_not_mem {U : Type} [Finite U] {le : U → U → Prop}
    (h : IsLinOrd le) (k : ℕ) (X : Set U) {v : U} (hv : v ∈ X)
    (hn : v ∉ extremal le k .max X) :
    (extremal le k .max X).ncard = k ∧ ∀ e ∈ extremal le k .max X, strict le v e :=
  (SmallLines.rank_facts (fun c b => strict le b c) (fun _ ha => ha.2 ha.1)
    (fun _ _ _ hab hbc => FormulaFacts.strict_trans h hbc hab)
    (fun _ _ hab => (SmallLines.strict_or h hab).symm) X k).2 v hv fun hlt => hn ⟨hv, hlt⟩

/-- The `1`-type of an element of a finite model is a `1`-type of the sentence. -/
theorem SmallLines.tp1_mem {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅 : Model χ χs A) (b : A) :
    tp1 O (scott χ χs) 𝔅.str b ∈ oneTypes O (scott χ χs) :=
  ⟨A, inferInstance, ⟨b⟩, 𝔅.str, b, 𝔅.ordered, rfl⟩

/-- The elements of `B_a^{δ,η}` of `1`-type `α` are the `m + 1` extremal elements of that type
on the side `δ` of the line of `a`. -/
theorem SmallLines.Btype_eq {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a : A) (δ : Side) (η : Extreme) (α : Set (Atom ν κ))
    (hα : α ∈ oneTypes O (scott χ χs)) :
    SmallLines.Btype 𝔅 a δ η α =
      extremal (𝔅.str.ord (.le 1)) (m + 1) η (𝔅.ofType α (𝔅.side a δ)) := by
  ext e
  constructor
  · rintro ⟨⟨α', _, he⟩, hte⟩
    have hα' : α' = α := by
      rw [← hte]
      cases η <;> exact he.1.2.symm
    rw [hα'] at he
    exact he
  · intro he
    refine ⟨⟨α, hα, he⟩, ?_⟩
    cases η <;> exact he.1.2

/-- A union of sets with at most `k` elements each, indexed by a finite set. -/
theorem SmallLines.ncard_biUnion_le {α β : Type} [Finite β] (S : Set α) (hS : S.Finite)
    (f : α → Set β) (k : ℕ) (hf : ∀ b ∈ S, (f b).ncard ≤ k) :
    {w | ∃ b ∈ S, w ∈ f b}.ncard ≤ S.ncard * k := by
  classical
  have h : {w | ∃ b ∈ S, w ∈ f b} =
      ↑(hS.toFinset.biUnion fun b => (Set.toFinite (f b)).toFinset) := by
    ext w
    simp
  rw [h, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card S hS]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun b hb => ?_
  rw [← Set.ncard_eq_toFinset_card]
  exact hf b ((Set.Finite.mem_toFinset hS).1 hb)

/-- A finite set whose elements are mapped into a finite set `T`, with at most `k` elements
over every point of `T`, has at most `|T| · k` elements. -/
theorem SmallLines.ncard_le_of_fibers {α β : Type} [Finite α] (S : Set α) (f : α → β)
    (T : Set β) (hT : T.Finite) (k : ℕ) (hmaps : ∀ b ∈ S, f b ∈ T)
    (hfib : ∀ t ∈ T, {b | b ∈ S ∧ f b = t}.ncard ≤ k) : S.ncard ≤ T.ncard * k := by
  classical
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite S), Set.ncard_eq_toFinset_card T hT, mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ k ?_
  · intro b hb
    exact (Set.Finite.mem_toFinset hT).2 (hmaps b ((Set.Finite.mem_toFinset _).1 hb))
  · intro t ht
    have h : (↑(Finset.filter (fun a => f a = t) (Set.toFinite S).toFinset) : Set α) =
        {b | b ∈ S ∧ f b = t} := by
      ext b
      simp
    rw [← Set.ncard_coe_finset, h]
    exact hfib t ((Set.Finite.mem_toFinset hT).1 ht)

/-- A formula has finitely many atoms. -/
theorem SmallLines.atoms_finite {ν κ : Type} : ∀ φ : Formula ν κ, φ.atoms.Finite
  | .verum => Set.finite_empty
  | .atom a => Set.finite_singleton a
  | .neg φ => SmallLines.atoms_finite φ
  | .and φ ψ => (SmallLines.atoms_finite φ).union (SmallLines.atoms_finite ψ)
  | .or φ ψ => (SmallLines.atoms_finite φ).union (SmallLines.atoms_finite ψ)
  | .ex _ φ => SmallLines.atoms_finite φ
  | .all _ φ => SmallLines.atoms_finite φ
  | .exGe _ _ φ => SmallLines.atoms_finite φ

/-- The predicate symbol of an atom, if it has one. -/
def SmallLines.predOf {ν κ : Type} : Atom ν κ → Option (ν × ℕ)
  | .rel P ts => some (P, ts.length)
  | _ => none

/-- A formula has finitely many predicate symbols. -/
theorem SmallLines.preds_finite {ν κ : Type} (φ : Formula ν κ) : φ.preds.Finite := by
  refine Set.Finite.subset
    (((SmallLines.atoms_finite φ).image SmallLines.predOf).preimage
      (Option.some_injective _).injOn) ?_
  rintro p ⟨ts, hts, hlen⟩
  refine ⟨Atom.rel p.1 ts, hts, ?_⟩
  show some (p.1, ts.length) = some p
  rw [hlen]

/-- A sentence without constants has finitely many atoms in `x` over its signature. -/
theorem SmallLines.sigAtoms_finite {ν κ : Type} (φ : Formula ν κ) (hc : φ.consts = ∅) :
    (sigAtoms O φ {Var.x}).Finite := by
  have hO : (O : Set OrdSym).Finite :=
    ((Set.finite_singleton (OrdSym.succ 2)).insert (OrdSym.le 2)).insert (OrdSym.le 1)
  refine Set.Finite.subset
    (((Set.finite_singleton (Atom.eq Term.x Term.x)).union
      (hO.image fun o => Atom.ord o Term.x Term.x)).union
      ((SmallLines.preds_finite φ).image fun p => Atom.rel p.1 (List.replicate p.2 Term.x)))
    ?_
  rintro a ⟨hsym, hcon, hvars⟩
  have hterm : ∀ t ∈ a.terms, t = Term.x := by
    intro t ht
    cases t with
    | var u =>
      have hu : u ∈ ({Var.x} : Set Var) := hvars ⟨_, ht, rfl⟩
      have hu' : u = Var.x := hu
      rw [hu']
      rfl
    | const c =>
      have hmem : c ∈ φ.consts := hcon ⟨_, ht, rfl⟩
      rw [hc] at hmem
      exact hmem.elim
  cases a with
  | eq s t =>
    left
    left
    rw [hterm s (by simp [Atom.terms]), hterm t (by simp [Atom.terms])]
    rfl
  | ord o s t =>
    left
    right
    exact ⟨o, hsym, by rw [hterm s (by simp [Atom.terms]), hterm t (by simp [Atom.terms])]⟩
  | rel P ts =>
    right
    refine ⟨(P, ts.length), hsym, ?_⟩
    show Atom.rel P (List.replicate ts.length Term.x) = Atom.rel P ts
    rw [(List.eq_replicate_iff.2 ⟨rfl, fun t ht => hterm t ht⟩ : ts = _)]
    simp

/-- A sentence in Scott normal form has finitely many `1`-types. -/
theorem SmallLines.oneTypes_finite {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) :
    (oneTypes O (scott χ χs)).Finite := by
  refine Set.Finite.subset (SmallLines.sigAtoms_finite _ hφ.2.2.2.1).finite_subsets ?_
  rintro τ ⟨A, _, _, 𝔄, a, _, rfl⟩
  exact fun α hα => hα.1

/-- The set `B_a^{δ,η}` has at most `|α_φ| · (m + 1)` elements. -/
theorem SmallLines.B_card {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (hφ : IsNormalForm O χ χs) (𝔅 : Model χ χs A) (a : A) (δ : Side)
    (η : Extreme) : (𝔅.B a δ η).ncard ≤ (oneTypes O (scott χ χs)).ncard * (m + 1) := by
  refine SmallLines.ncard_le_of_fibers _ (tp1 O (scott χ χs) 𝔅.str) _
    (SmallLines.oneTypes_finite hφ) _ (fun b _ => SmallLines.tp1_mem 𝔅 b) ?_
  intro α hα
  have h := SmallLines.Btype_eq 𝔅 a δ η α hα
  unfold SmallLines.Btype at h
  rw [h]
  exact SmallLines.extremal_card_le (SmallLines.le1 𝔅) _ _ _

/-- Not in the paper: the proof speaks of the sets `C_a` of `𝔄`, which are defined from fixed
witnessing sets; as in the paragraph on the lines of a model, a witnessing set of size at most
`m`, each of whose elements serves some demand, is fixed for every element.

Paper uses: none -/
theorem SmallLines.fix_witnesses {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) {A : Type} (𝔄 : Struct ν κ A) (hord : Ordered O 𝔄)
    (hmod : 𝔄.Models (scott χ χs)) : ∃ 𝔄₀ : Model χ χs A, 𝔄₀.str = 𝔄 := by
  classical
  have hsc := (SmallLines.models_scott_iff χ χs 𝔄).1 hmod
  choose w hw using hsc.2
  refine ⟨
    { str := 𝔄
      ordered := hord
      models := hmod
      wst := fun a => Set.range fun i => w i a
      wst_ne := ?_
      wst_serves := ?_
      wst_used := ?_
      wst_card := ?_ }, rfl⟩
  · rintro a ⟨i, hi⟩
    exact (hw i a).1 hi.symm
  · exact fun a t => ⟨w t a, ⟨t, rfl⟩, (hw t a).2⟩
  · rintro a _ ⟨t, rfl⟩
    exact ⟨t, (hw t a).2⟩
  · intro a
    have h := Set.ncard_image_le (f := fun i => w i a) (Set.toFinite (Set.univ : Set (Fin m)))
    rw [Set.image_univ, Set.ncard_univ, Nat.card_fin] at h
    exact h

/-- The set `B_a^δ` has at most `2(m+1)|α_φ|` elements, so the elements of `C_a^{δ,×}` of
`1`-type `α` that are witnesses of elements of `B_a^δ` number at most `M - 1`.

Paper: "The set~$\domB_{\ela}^{\downarrow}$ has at most $2(m{+}1)|\tpone{\varphi}|$
elements, so at most $\rmM{-}1$ of the~$\elb_j$ are witnesses of elements
of~$\domB_{\ela}^{\downarrow}$."
Paper uses: none -/
theorem SmallLines.step1 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (hφ : IsNormalForm O χ χs) (𝔅 : Model χ χs A) (a : A) (δ : Side)
    (α : Set (Atom ν κ)) :
    (SmallLines.Bside 𝔅 a δ).ncard ≤ 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard ∧
      {b | b ∈ 𝔅.Ccross a δ ∧ tp1 O (scott χ χs) 𝔅.str b = α ∧
        ∃ c ∈ SmallLines.Bside 𝔅 a δ, b ∈ 𝔅.wst c}.ncard + 1 ≤ boundM χ χs := by
  have hside : (SmallLines.Bside 𝔅 a δ).ncard
      ≤ 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard := by
    have hsub : SmallLines.Bside 𝔅 a δ ⊆ 𝔅.B a δ .min ∪ 𝔅.B a δ .max := by
      rintro b ⟨η, hb⟩
      cases η
      · exact Or.inl hb
      · exact Or.inr hb
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le (𝔅.B a δ .min) (𝔅.B a δ .max)
    have h3 := SmallLines.B_card hφ 𝔅 a δ .min
    have h4 := SmallLines.B_card hφ 𝔅 a δ .max
    have h5 : 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard =
        (oneTypes O (scott χ χs)).ncard * (m + 1) +
          (oneTypes O (scott χ χs)).ncard * (m + 1) := by ring
    rw [h5]
    exact le_trans h1 (le_trans h2 (Nat.add_le_add h3 h4))
  refine ⟨hside, ?_⟩
  have hw : {b | b ∈ 𝔅.Ccross a δ ∧ tp1 O (scott χ χs) 𝔅.str b = α ∧
      ∃ c ∈ SmallLines.Bside 𝔅 a δ, b ∈ 𝔅.wst c}.ncard
      ≤ (SmallLines.Bside 𝔅 a δ).ncard * m := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (SmallLines.ncard_biUnion_le (SmallLines.Bside 𝔅 a δ) (Set.toFinite _) 𝔅.wst m
        fun c _ => 𝔅.wst_card c)
    exact fun b hb => hb.2.2
  have h6 : boundM χ χs = 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard * m + 1 := by
    unfold boundM
    ring
  rw [h6]
  exact Nat.add_le_add_right (le_trans hw (Nat.mul_le_mul_right m hside)) 1

/-- Not in the paper: a witness `v` of `d` is distinct from `d`, and `⪯₁` is a linear order, so
`v` lies to the left or to the right of `d`.

Paper uses: none -/
theorem SmallLines.left_or_right {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔅 : Model χ χs A) (d v : A) (hv : v ∈ 𝔅.wst d) :
    SmallLines.Beyond 𝔅 .min v d ∨ SmallLines.Beyond 𝔅 .max v d := by
  have hne : v ≠ d := fun h => 𝔅.wst_ne d (h ▸ hv)
  exact SmallLines.strict_or (SmallLines.le1 𝔅) hne

/-- For `v` on the side `δ` of the line of `a` and outside `B_a`, the set
`B_a^{δ,η}(tp(v))` has exactly `m + 1` elements, all of them strictly beyond `v` in the
direction `η`, and at most `m` of them are witnesses of `d`.

Paper: "As $\elv \notin \domB_{\ela}$, the set
$\domB_{\ela}^{\downarrow,\min}(\tp{\strA}{\elv})$ consists of $m{+}1$ elements
to the left of~$\elv$, at most $m$ of which are witnesses of~$\eld$."
Paper uses: none -/
theorem SmallLines.step2 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅 : Model χ χs A) (a d v : A) (δ : Side) (η : Extreme)
    (hvside : v ∈ 𝔅.side a δ) (hvB : v ∉ 𝔅.Ball a) :
    (SmallLines.Btype 𝔅 a δ η (tp1 O (scott χ χs) 𝔅.str v)).ncard = m + 1 ∧
      (∀ e ∈ SmallLines.Btype 𝔅 a δ η (tp1 O (scott χ χs) 𝔅.str v),
        SmallLines.Beyond 𝔅 η e v) ∧
      (SmallLines.Btype 𝔅 a δ η (tp1 O (scott χ χs) 𝔅.str v) ∩ 𝔅.wst d).ncard ≤ m := by
  have hα := SmallLines.tp1_mem 𝔅 v
  have h1 := SmallLines.le1 𝔅
  rw [SmallLines.Btype_eq 𝔅 a δ η _ hα]
  have hvX : v ∈ 𝔅.ofType (tp1 O (scott χ χs) 𝔅.str v) (𝔅.side a δ) := ⟨hvside, rfl⟩
  have hvn : v ∉ extremal (𝔅.str.ord (.le 1)) (m + 1) η
      (𝔅.ofType (tp1 O (scott χ χs) 𝔅.str v) (𝔅.side a δ)) :=
    fun h => hvB ⟨δ, η, _, hα, h⟩
  have hlast : (extremal (𝔅.str.ord (.le 1)) (m + 1) η
      (𝔅.ofType (tp1 O (scott χ χs) 𝔅.str v) (𝔅.side a δ)) ∩ 𝔅.wst d).ncard ≤ m :=
    le_trans (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)) (𝔅.wst_card d)
  cases η
  · obtain ⟨hc, hb⟩ := SmallLines.extremal_min_of_not_mem h1 (m + 1) _ hvX hvn
    exact ⟨hc, hb, hlast⟩
  · obtain ⟨hc, hb⟩ := SmallLines.extremal_max_of_not_mem h1 (m + 1) _ hvX hvn
    exact ⟨hc, hb, hlast⟩

/-- Let `d` lie on the side of the line of `a` opposite to `δ` and not be the spared element,
let `v` lie on the side `δ` and beyond `d` in the direction `η` of `⪯₁`, and let `e` be an
element of `B_a^{δ,η}(tp(v))` beyond `v` in the direction `η`. Then giving `(d, e)` the `2`-type
of `(d, v)` is legal.

Paper: "Notice that this operation is legal: $\ele$ and~$\elv$ have the same $1$-type,
both lie to the left of and below~$\eld$, and neither is close to~$\eld$, as
$\eld$ lies above the $\pS_2$-successor of~$\ela$."
Paper uses: none -/
theorem SmallLines.step3 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a d v e : A) (δ : Side) (η : Extreme)
    (hd : d ∈ 𝔅.side a (opp δ)) (hsp : ¬ SmallLines.Spared 𝔅 a δ d) (hv : v ∈ 𝔅.side a δ)
    (he : e ∈ SmallLines.Btype 𝔅 a δ η (tp1 O (scott χ χs) 𝔅.str v))
    (hev : SmallLines.Beyond 𝔅 η e v) (hvd : SmallLines.Beyond 𝔅 η v d) :
    SmallLines.Legal 𝔅 d v e := by
  have h1 := SmallLines.le1 𝔅
  have h2 := LineFacts.le₂_linear 𝔅
  have hes : e ∈ 𝔅.side a δ := SmallLines.B_side 𝔅 a δ η he.1
  have hclose : ∀ x, x ∈ 𝔅.side a δ → ¬ Close O 𝔅.str d x := by
    rintro x hx ⟨_, i, hi, hs⟩
    have hi2 : i = 2 := by simpa [O] using hi
    subst hi2
    rw [LineFacts.succ_eq 𝔅] at hs
    cases δ
    · have hx' : 𝔅.str.ord (.le 2) x a := hx
      have hd' : ¬ 𝔅.str.ord (.le 2) d a := hd
      rcases hs with hs | hs
      · exact hd' (h2.trans d x a hs.1.1 hx')
      · by_cases hxa : x = a
        · apply hsp
          show 𝔅.str.ord (.succ 2) a d
          rw [LineFacts.succ_eq 𝔅, ← hxa]
          exact hs
        · exact hs.2 ⟨a, ⟨hx', fun hax => hxa (h2.antisymm x a hx' hax)⟩,
            SmallLines.strict_of_not_le h2 hd'⟩
    · have hx' : ¬ 𝔅.str.ord (.le 2) x a := hx
      have hd' : 𝔅.str.ord (.le 2) d a := hd
      have hda : d ≠ a := hsp
      rcases hs with hs | hs
      · exact hs.2 ⟨a, ⟨hd', fun had => hda (h2.antisymm d a hd' had)⟩,
          SmallLines.strict_of_not_le h2 hx'⟩
      · exact hx' (h2.trans x d a hs.1.1 hd')
  refine ⟨he.2, ⟨?_, ?_⟩, hclose e hes, hclose v hv⟩
  · cases η
    · have hev' : strict (𝔅.str.ord (.le 1)) e v := hev
      have hvd' : strict (𝔅.str.ord (.le 1)) v d := hvd
      have hed := FormulaFacts.strict_trans h1 hev' hvd'
      exact ⟨⟨fun h => absurd h hed.2, fun h => absurd h hvd'.2⟩,
        ⟨fun _ => hvd'.1, fun _ => hed.1⟩⟩
    · have hev' : strict (𝔅.str.ord (.le 1)) v e := hev
      have hvd' : strict (𝔅.str.ord (.le 1)) d v := hvd
      have hde := FormulaFacts.strict_trans h1 hvd' hev'
      exact ⟨⟨fun _ => hvd'.1, fun _ => hde.1⟩,
        ⟨fun h => absurd h hde.2, fun h => absurd h hvd'.2⟩⟩
  · cases δ
    · have hv' : 𝔅.str.ord (.le 2) v a := hv
      have he' : 𝔅.str.ord (.le 2) e a := hes
      have hd' : ¬ 𝔅.str.ord (.le 2) d a := hd
      have hnde : ¬ 𝔅.str.ord (.le 2) d e := fun h => hd' (h2.trans d e a h he')
      have hndv : ¬ 𝔅.str.ord (.le 2) d v := fun h => hd' (h2.trans d v a h hv')
      exact ⟨⟨fun h => absurd h hnde, fun h => absurd h hndv⟩,
        ⟨fun _ => (h2.total v d).resolve_right hndv,
          fun _ => (h2.total e d).resolve_right hnde⟩⟩
    · have hv' : ¬ 𝔅.str.ord (.le 2) v a := hv
      have he' : ¬ 𝔅.str.ord (.le 2) e a := hes
      have hd' : 𝔅.str.ord (.le 2) d a := hd
      have hned : ¬ 𝔅.str.ord (.le 2) e d := fun h => he' (h2.trans e d a h hd')
      have hnvd : ¬ 𝔅.str.ord (.le 2) v d := fun h => hv' (h2.trans v d a h hd')
      exact ⟨⟨fun _ => (h2.total d v).resolve_right hnvd,
          fun _ => (h2.total d e).resolve_right hned⟩,
        ⟨fun h => absurd h hned, fun h => absurd h hnvd⟩⟩

/-- A legal operation yields a model: if `v` is a witness of `d`, `e` is no witness of `d` and
`d` is no witness of `e`, then giving `(d, e)` the `2`-type of `(d, v)` and fixing `e` instead
of `v` as a witness of `d` yields a model with witnessing sets, with the same orders and
`1`-types.

Paper: "So the orders survive, the imposed $2$-type was realised before and hence
entails~$\chi$, and no witness is lost: $\ele$ was no witness of~$\eld$, and
$\eld$ is no witness of~$\ele \in \domB_{\ela}^{\downarrow}$ by the choice of
the~$\eld_j$."
Paper uses: none -/
theorem SmallLines.step4 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (hφ : IsNormalForm O χ χs) (𝔅 : Model χ χs A) (d v e : A)
    (hv : v ∈ 𝔅.wst d) (hlegal : SmallLines.Legal 𝔅 d v e) (hed : e ∉ 𝔅.wst d)
    (hde : d ∉ 𝔅.wst e) :
    ∃ 𝔅' : Model χ χs A, SmallLines.Same 𝔅 𝔅' ∧
      𝔅'.wst d = insert e (𝔅.wst d \ {v}) ∧ ∀ b, b ≠ d → 𝔅'.wst b = 𝔅.wst b := by
  classical
  have hdv : d ≠ v := fun h => 𝔅.wst_ne d (h ▸ hv)
  have hne : d ≠ e := by
    intro h
    have h1 := SmallLines.le1 𝔅
    have hs := hlegal.2.1.1
    rw [← h] at hs
    exact hdv (h1.antisymm d v (hs.1.1 (h1.refl d)) (hs.2.1 (h1.refl d)))
  have hold := (SmallLines.models_scott_iff χ χs 𝔅.str).1 𝔅.models
  have hsatχ := SmallLines.retype_sat hφ 𝔅 hlegal hne hdv χ hφ.1 (FormulaFacts.atoms_chi χ χs)
  have hsats := fun i => SmallLines.retype_sat hφ 𝔅 hlegal hne hdv (χs i) (hφ.2.1 i)
    (FormulaFacts.atoms_chis χ χs i)
  have hχ : ∀ p q, (SmallLines.retype 𝔅.str d v e).Sat (asg p q) χ := by
    intro p q
    by_cases h1 : p = d ∧ q = e
    · rw [h1.1, h1.2]
      exact hsatχ.1.2 (hold.1 d v)
    · by_cases h2 : p = e ∧ q = d
      · rw [h2.1, h2.2]
        exact hsatχ.2.1.2 (hold.1 v d)
      · exact (hsatχ.2.2 p q h1 h2).2 (hold.1 p q)
  have hkeep : ∀ b w (t : Fin m), w ∈ 𝔅.wst b →
      ((SmallLines.retype 𝔅.str d v e).Sat (asg b w) (χs t) ↔
        𝔅.str.Sat (asg b w) (χs t)) := by
    intro b w t hw
    apply (hsats t).2.2 b w
    · rintro ⟨rfl, rfl⟩
      exact hed hw
    · rintro ⟨rfl, rfl⟩
      exact hde hw
  have hwd : (fun b => if b = d then insert e (𝔅.wst d \ {v}) else 𝔅.wst b) d
      = insert e (𝔅.wst d \ {v}) := if_pos rfl
  have hwo : ∀ b, b ≠ d →
      (fun b => if b = d then insert e (𝔅.wst d \ {v}) else 𝔅.wst b) b = 𝔅.wst b :=
    fun b hb => if_neg hb
  generalize (fun b => if b = d then insert e (𝔅.wst d \ {v}) else 𝔅.wst b) = wst' at hwd hwo
  have hserves : ∀ b (t : Fin m), ∃ w ∈ wst' b,
      (SmallLines.retype 𝔅.str d v e).Sat (asg b w) (χs t) := by
    intro b t
    obtain ⟨w, hw, hsat⟩ := 𝔅.wst_serves b t
    by_cases hb : b = d
    · rw [hb] at hw hsat ⊢
      by_cases hwv : w = v
      · rw [hwv] at hsat
        exact ⟨e, by rw [hwd]; exact Set.mem_insert _ _, (hsats t).1.2 hsat⟩
      · exact ⟨w, by rw [hwd]; exact Set.mem_insert_of_mem _ ⟨hw, hwv⟩,
          (hkeep d w t hw).2 hsat⟩
    · exact ⟨w, by rw [hwo b hb]; exact hw, (hkeep b w t hw).2 hsat⟩
  have hused : ∀ b, ∀ w ∈ wst' b, ∃ t : Fin m,
      (SmallLines.retype 𝔅.str d v e).Sat (asg b w) (χs t) := by
    intro b w hw
    by_cases hb : b = d
    · rw [hb] at hw ⊢
      rw [hwd] at hw
      rcases hw with rfl | ⟨hw, _⟩
      · obtain ⟨t, ht⟩ := 𝔅.wst_used d v hv
        exact ⟨t, (hsats t).1.2 ht⟩
      · obtain ⟨t, ht⟩ := 𝔅.wst_used d w hw
        exact ⟨t, (hkeep d w t hw).2 ht⟩
    · rw [hwo b hb] at hw
      obtain ⟨t, ht⟩ := 𝔅.wst_used b w hw
      exact ⟨t, (hkeep b w t hw).2 ht⟩
  have hnotin : ∀ b, b ∉ wst' b := by
    intro b hb'
    by_cases hb : b = d
    · rw [hb, hwd] at hb'
      rcases hb' with h | ⟨h, _⟩
      · exact hne h
      · exact 𝔅.wst_ne d h
    · rw [hwo b hb] at hb'
      exact 𝔅.wst_ne b hb'
  have hcard : ∀ b, (wst' b).ncard ≤ m := by
    intro b
    by_cases hb : b = d
    · rw [hb, hwd]
      calc (insert e (𝔅.wst d \ {v})).ncard ≤ (𝔅.wst d \ {v}).ncard + 1 :=
            Set.ncard_insert_le _ _
        _ = (𝔅.wst d).ncard := Set.ncard_sdiff_singleton_add_one hv (Set.toFinite _)
        _ ≤ m := 𝔅.wst_card d
    · rw [hwo b hb]
      exact 𝔅.wst_card b
  have hmodels : (SmallLines.retype 𝔅.str d v e).Models (scott χ χs) :=
    (SmallLines.models_scott_iff χ χs _).2 ⟨hχ, fun i p => by
      obtain ⟨w, hw, hsat⟩ := hserves p i
      exact ⟨w, fun h => hnotin p (h ▸ hw), hsat⟩⟩
  refine ⟨
    { str := SmallLines.retype 𝔅.str d v e
      ordered := 𝔅.ordered
      models := hmodels
      wst := wst'
      wst_ne := hnotin
      wst_serves := hserves
      wst_used := hused
      wst_card := hcard }, ⟨rfl, fun b => ?_⟩, hwd, hwo⟩
  have hbb : ∀ α ∈ sigAtoms O (scott χ χs) {Var.x},
      ((SmallLines.retype 𝔅.str d v e).HoldsAtom (asg b b) α ↔
        𝔅.str.HoldsAtom (asg b b) α) := by
    intro α hα
    refine SmallLines.retype_atom_other 𝔅.str hne (asg b b)
      (fun h => hne (h.1.symm.trans h.2)) (fun h => hne (h.2.symm.trans h.1)) α
      (SmallLines.terms_var' fun c hc => ?_)
    have hc' := hα.2.1 hc
    rw [hφ.2.2.2.1] at hc'
    exact hc'
  ext α
  exact ⟨fun h => ⟨h.1, (hbb α h.1).1 h.2⟩, fun h => ⟨h.1, (hbb α h.1).2 h.2⟩⟩

/-- If, in every model, a witness outside `B_a` of some `d_j` on the side `δ` of the line of
`a` can be replaced by an element of `B_a^δ`, then repeating this yields a model that arises
from `𝔅` by the construction for `C_a^{δ,×}`.

Paper: "Doing so for all~$\eld_j$ and all their witnesses below the line of~$\ela$, and
then for all~$\alpha$, we obtain $\strA' \models \varphi$"
Paper uses: none -/
theorem SmallLines.step5 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅 : Model χ χs A) (a : A) (δ : Side)
    (hstep : ∀ ℭ : Model χ χs A, ∀ d ∈ SmallLines.D ℭ a δ, ∀ v ∈ ℭ.wst d, v ∈ ℭ.side a δ →
      v ∈ ℭ.Ball a ∨ ∃ ℭ' : Model χ χs A, ∃ e ∈ SmallLines.Bside ℭ a δ,
        SmallLines.Same ℭ ℭ' ∧ ℭ'.wst d = insert e (ℭ.wst d \ {v}) ∧
          ∀ b, b ≠ d → ℭ'.wst b = ℭ.wst b) :
    ∃ 𝔅' : Model χ χs A, SmallLines.RewiredAt 𝔅 𝔅' a δ := by
  exact SmallLines.rewire_all 𝔅 a δ hstep _ 𝔅 ⟨rfl, fun _ => rfl⟩ (fun _ _ => rfl)
    (fun _ _ => rfl) rfl

/-- After the construction for `C_a^{δ,×}`, this set has at most `|α_φ| · M` elements: of every
`1`-type, it keeps only witnesses of elements of `B_a^δ`, at most `M - 1` of them, and the
spared element.

Paper: "in which
$|\domC_{\ela}^{\downarrow,\times}| \leqslant |\tpone{\varphi}| \cdot \rmM$."
Paper uses: none -/
theorem SmallLines.step6 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (hφ : IsNormalForm O χ χs) (𝔅 𝔅' : Model χ χs A) (a : A) (δ : Side)
    (hrew : SmallLines.RewiredAt 𝔅 𝔅' a δ)
    (hcount : ∀ α : Set (Atom ν κ), {b | b ∈ 𝔅.Ccross a δ ∧ tp1 O (scott χ χs) 𝔅.str b = α ∧
      ∃ c ∈ SmallLines.Bside 𝔅 a δ, b ∈ 𝔅.wst c}.ncard + 1 ≤ boundM χ χs) :
    (𝔅'.Ccross a δ).ncard ≤ (oneTypes O (scott χ χs)).ncard * boundM χ χs := by
  have hB : ∀ a δ η, 𝔅'.B a δ η = 𝔅.B a δ η := fun a δ η => by rw [SmallLines.B_eq hrew.1]
  have hsp : {b | SmallLines.Spared 𝔅 a δ b}.ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro x hx y hy
    cases δ
    · have hx' : 𝔅.str.ord (.succ 2) a x := hx
      have hy' : 𝔅.str.ord (.succ 2) a y := hy
      rw [LineFacts.succ_eq 𝔅] at hx' hy'
      exact FormulaFacts.succ_unique (LineFacts.le₂_linear 𝔅) hx' hy'
    · have hx' : x = a := hx
      have hy' : y = a := hy
      rw [hx', hy']
  refine SmallLines.ncard_le_of_fibers _ (tp1 O (scott χ χs) 𝔅.str) _
    (SmallLines.oneTypes_finite hφ) _ (fun b _ => SmallLines.tp1_mem 𝔅 b) ?_
  intro α _
  have hsub : {b | b ∈ 𝔅'.Ccross a δ ∧ tp1 O (scott χ χs) 𝔅.str b = α} ⊆
      {b | b ∈ 𝔅.Ccross a δ ∧ tp1 O (scott χ χs) 𝔅.str b = α ∧
        ∃ c ∈ SmallLines.Bside 𝔅 a δ, b ∈ 𝔅.wst c} ∪ {b | SmallLines.Spared 𝔅 a δ b} := by
    rintro b ⟨hb, hbα⟩
    rw [SmallLines.ccross_iff hrew.1 hB] at hb
    have hnD : b ∉ SmallLines.D 𝔅 a δ := by
      intro hD
      obtain ⟨w, hw, hws, hwB⟩ := hb.2
      exact hwB ((hrew.2.1 b hD).1 ⟨hw, hws⟩)
    rw [hrew.2.2 b hnD] at hb
    have hbC : b ∈ 𝔅.Ccross a δ := hb
    by_cases hs : SmallLines.Spared 𝔅 a δ b
    · exact Or.inr hs
    · left
      refine ⟨hbC, hbα, ?_⟩
      by_contra hno
      exact hnD ⟨hbC, fun c hc hbc => hno ⟨c, hc, hbc⟩, hs⟩
  exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    (le_trans (Set.ncard_union_le _ _) (le_trans (Nat.add_le_add_left hsp _) (hcount α)))

/-- If `C_a^{↓,×}` has at most `K` elements before the construction for `C_a^{↑,×}` and
`C_a^{↑,×}` at most `K` after it, then after it both sets `C_a^{δ,×}` have at most `K` elements.
The paper states the bound on `C_a^{↓,×}` in `𝔄''` without a reason.
The evident argument: the construction for `C_a^{↑,×}` changes no witness of an element above
the line of `a`.

Paper: "The analogous construction for~$\domC_{\ela}^{\uparrow,\times}$, applied
to~$\strA'$ and discounting~$\ela$ from $\elb_1, \ldots, \elb_k$ instead of its
successor, yields $\strA'' \models \varphi$ in which both sets
$\domC_{\ela}^{\delta,\times}$ are bounded as given above."
Paper uses: none -/
theorem SmallLines.step7 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅' 𝔅'' : Model χ χs A) (a : A) (K : ℕ)
    (hup : SmallLines.RewiredAt 𝔅' 𝔅'' a .above)
    (hc' : (𝔅'.Ccross a .below).ncard ≤ K) (hc'' : (𝔅''.Ccross a .above).ncard ≤ K) :
    ∀ δ, (𝔅''.Ccross a δ).ncard ≤ K := by
  intro δ
  cases δ
  · refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hc'
    intro d hd
    have hB : ∀ a δ η, 𝔅''.B a δ η = 𝔅'.B a δ η := fun a δ η => by rw [SmallLines.B_eq hup.1]
    rw [SmallLines.ccross_iff hup.1 hB] at hd
    have hnD : d ∉ SmallLines.D 𝔅' a .above := fun hD =>
      (SmallLines.mem_side_opp 𝔅' a d .below).1 hd.1 hD.1.1
    rw [hup.2.2 d hnD] at hd
    exact hd
  · exact hc''

/-- `C_a^{δ,wst}` has at most `m` times as many elements as `C_a^{δ,×}`.
The paper states this without a reason.
The evident argument: every element of `C_a^{δ,wst}` is one of the at most `m` witnesses of an
element of `C_a^{δ,×}`.

Paper: "As also
$|\domC_{\ela}^{\delta,\mathrm{wst}}| \leqslant
m|\domC_{\ela}^{\delta,\times}|$,"
Paper uses: none -/
theorem SmallLines.step8 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅 : Model χ χs A) (a : A) (δ : Side) :
    (𝔅.Cwst a δ).ncard ≤ m * (𝔅.Ccross a δ).ncard := by
  have h := SmallLines.ncard_biUnion_le (𝔅.Ccross a δ) (Set.toFinite _) 𝔅.wst m
    fun c _ => 𝔅.wst_card c
  rw [mul_comm]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) h
  exact fun w hw => hw.1

/-- If both sets `C_a^{δ,×}` have at most `|α_φ| · M` elements and both sets `C_a^{δ,wst}` at
most `m` times as many, then the line of `a` has at most `L` elements.

Paper: "the line of~$\ela$ in~$\strA''$ has at most
$\rmL$~elements: besides~$\domC_{\ela}$, it contains only~$\ela$, at most two
$\pS_2$-neighbours, at most $m$~witnesses, and at most
$4(m{+}1)|\tpone{\varphi}|$ extremal elements."
Paper uses: none -/
theorem SmallLines.step9 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (hφ : IsNormalForm O χ χs) (𝔅 : Model χ χs A) (a : A)
    (hcross : ∀ δ, (𝔅.Ccross a δ).ncard ≤ (oneTypes O (scott χ χs)).ncard * boundM χ χs)
    (hwst : ∀ δ, (𝔅.Cwst a δ).ncard ≤ m * (𝔅.Ccross a δ).ncard) :
    (𝔅.lineOf a).dom.ncard ≤ boundL χ χs := by
  have h2 := LineFacts.le₂_linear 𝔅
  have hsucc : {b | 𝔅.str.ord (.succ 2) a b}.ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro x hx y hy
    have hx' : 𝔅.str.ord (.succ 2) a x := hx
    have hy' : 𝔅.str.ord (.succ 2) a y := hy
    rw [LineFacts.succ_eq 𝔅] at hx' hy'
    exact FormulaFacts.succ_unique h2 hx' hy'
  have hpred : {b | 𝔅.str.ord (.succ 2) b a}.ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro x hx y hy
    have hx' : 𝔅.str.ord (.succ 2) x a := hx
    have hy' : 𝔅.str.ord (.succ 2) y a := hy
    rw [LineFacts.succ_eq 𝔅] at hx' hy'
    exact FormulaFacts.pred_unique h2 hx' hy'
  have hBall : (𝔅.Ball a).ncard ≤ 4 * (m + 1) * (oneTypes O (scott χ χs)).ncard := by
    have hsub : 𝔅.Ball a ⊆ (𝔅.B a .below .min ∪ 𝔅.B a .below .max) ∪
        (𝔅.B a .above .min ∪ 𝔅.B a .above .max) := by
      rintro b ⟨δ, η, hb⟩
      cases δ <;> cases η
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hb)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 := Set.ncard_union_le (𝔅.B a .below .min ∪ 𝔅.B a .below .max)
      (𝔅.B a .above .min ∪ 𝔅.B a .above .max)
    have h4 := Set.ncard_union_le (𝔅.B a .below .min) (𝔅.B a .below .max)
    have h5 := Set.ncard_union_le (𝔅.B a .above .min) (𝔅.B a .above .max)
    have h6 := SmallLines.B_card hφ 𝔅 a .below .min
    have h7 := SmallLines.B_card hφ 𝔅 a .below .max
    have h8 := SmallLines.B_card hφ 𝔅 a .above .min
    have h9 := SmallLines.B_card hφ 𝔅 a .above .max
    have h10 : 4 * (m + 1) * (oneTypes O (scott χ χs)).ncard =
        (oneTypes O (scott χ χs)).ncard * (m + 1) + (oneTypes O (scott χ χs)).ncard * (m + 1) +
          ((oneTypes O (scott χ χs)).ncard * (m + 1) +
            (oneTypes O (scott χ χs)).ncard * (m + 1)) := by ring
    rw [h10]
    exact le_trans h1 (le_trans h3 (Nat.add_le_add (le_trans h4 (Nat.add_le_add h6 h7))
      (le_trans h5 (Nat.add_le_add h8 h9))))
  have hCall : (𝔅.Call a).ncard
      ≤ 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard * boundM χ χs := by
    have hsub : 𝔅.Call a ⊆ (𝔅.Ccross a .below ∪ 𝔅.Cwst a .below) ∪
        (𝔅.Ccross a .above ∪ 𝔅.Cwst a .above) := by
      rintro b ⟨δ, hb⟩
      cases δ
      · exact Or.inl hb
      · exact Or.inr hb
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 := Set.ncard_union_le (𝔅.Ccross a .below ∪ 𝔅.Cwst a .below)
      (𝔅.Ccross a .above ∪ 𝔅.Cwst a .above)
    have h4 := Set.ncard_union_le (𝔅.Ccross a .below) (𝔅.Cwst a .below)
    have h5 := Set.ncard_union_le (𝔅.Ccross a .above) (𝔅.Cwst a .above)
    have h6 := le_trans (hwst .below) (Nat.mul_le_mul_left m (hcross .below))
    have h7 := le_trans (hwst .above) (Nat.mul_le_mul_left m (hcross .above))
    have h8 : 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard * boundM χ χs =
        (oneTypes O (scott χ χs)).ncard * boundM χ χs +
            m * ((oneTypes O (scott χ χs)).ncard * boundM χ χs) +
          ((oneTypes O (scott χ χs)).ncard * boundM χ χs +
            m * ((oneTypes O (scott χ χs)).ncard * boundM χ χs)) := by ring
    rw [h8]
    exact le_trans h1 (le_trans h3 (Nat.add_le_add
      (le_trans h4 (Nat.add_le_add (hcross .below) h6))
      (le_trans h5 (Nat.add_le_add (hcross .above) h7))))
  have hP : 𝔅.P a ⊆ (((({a} ∪ {b | 𝔅.str.ord (.succ 2) a b}) ∪
      {b | 𝔅.str.ord (.succ 2) b a}) ∪ 𝔅.wst a) ∪ 𝔅.Ball a) ∪ 𝔅.Call a := by
    rintro b (hb | hb | hb | hb | hb | hb)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
    · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hb
  have h1 := Set.ncard_le_ncard hP (Set.toFinite _)
  have h3 := Set.ncard_union_le (((({a} ∪ {b | 𝔅.str.ord (.succ 2) a b}) ∪
      {b | 𝔅.str.ord (.succ 2) b a}) ∪ 𝔅.wst a) ∪ 𝔅.Ball a) (𝔅.Call a)
  have h4 := Set.ncard_union_le ((({a} ∪ {b | 𝔅.str.ord (.succ 2) a b}) ∪
      {b | 𝔅.str.ord (.succ 2) b a}) ∪ 𝔅.wst a) (𝔅.Ball a)
  have h5 := Set.ncard_union_le (({a} ∪ {b | 𝔅.str.ord (.succ 2) a b}) ∪
      {b | 𝔅.str.ord (.succ 2) b a}) (𝔅.wst a)
  have h6 := Set.ncard_union_le ({a} ∪ {b | 𝔅.str.ord (.succ 2) a b})
      {b | 𝔅.str.ord (.succ 2) b a}
  have h7 := Set.ncard_union_le {a} {b | 𝔅.str.ord (.succ 2) a b}
  have h8 : ({a} : Set A).ncard = 1 := Set.ncard_singleton a
  have h9 := 𝔅.wst_card a
  show (𝔅.P a).ncard ≤ boundL χ χs
  unfold boundL
  linarith

/-- Models with the same orders and `1`-types have the same sets `B_a^{δ,η}`.

Paper: "The sets~$\domB$ depend only on $1$-types and orders, which have not changed."
Paper uses: none -/
theorem SmallLines.step10 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅'' : Model χ χs A) (hsame : SmallLines.Same 𝔅 𝔅'') :
    ∀ a δ η, 𝔅''.B a δ η = 𝔅.B a δ η := by
  intro a δ η
  rw [SmallLines.B_eq hsame]

/-- After the two constructions at `a`, an element off the side `δ` of the line of `a` whose
witnessing set has changed was in `C_a^{δ,×}`, has now all its witnesses on the side `δ` in
`B_a`, and has kept its witnesses off the side `δ`. -/
theorem SmallLines.rewired_twice {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅' 𝔅'' : Model χ χs A) (a : A)
    (hdown : SmallLines.RewiredAt 𝔅 𝔅' a .below) (hup : SmallLines.RewiredAt 𝔅' 𝔅'' a .above)
    (δ : Side) (d : A) (hdside : d ∉ 𝔅.side a δ) (hne : 𝔅''.wst d ≠ 𝔅.wst d) :
    d ∈ 𝔅.Ccross a δ ∧ 𝔅''.wst d ∩ 𝔅.side a δ ⊆ 𝔅.Ball a ∧
      𝔅''.wst d \ 𝔅.side a δ = 𝔅.wst d \ 𝔅.side a δ := by
  cases δ
  · have hnD : d ∉ SmallLines.D 𝔅' a .above := by
      intro hD
      have h := hD.1.1
      rw [SmallLines.side_eq hdown.1] at h
      exact hdside h
    have heq : 𝔅''.wst d = 𝔅'.wst d := hup.2.2 d hnD
    have hD : d ∈ SmallLines.D 𝔅 a .below := by
      by_contra hD
      exact hne (heq.trans (hdown.2.2 d hD))
    rw [heq]
    exact ⟨hD.1, hdown.2.1 d hD⟩
  · have hnD : d ∉ SmallLines.D 𝔅 a .below := fun hD => hdside hD.1.1
    have heq : 𝔅'.wst d = 𝔅.wst d := hdown.2.2 d hnD
    have hD : d ∈ SmallLines.D 𝔅' a .above := by
      by_contra hD
      exact hne ((hup.2.2 d hD).trans heq)
    have h := hup.2.1 d hD
    rw [SmallLines.side_eq hdown.1, SmallLines.Ball_eq hdown.1, heq] at h
    refine ⟨?_, h⟩
    have hC := hD.1
    rw [SmallLines.ccross_iff hdown.1 (fun a δ η => by rw [SmallLines.B_eq hdown.1]), heq]
      at hC
    exact hC

/-- After the two constructions at `a`, an element off the side `δ` of the line of `a` whose
witnessing set has changed was in `C_a^{δ,×}`.

Paper: "Only the elements~$\eld$ removed from
$\domC_{\ela}^{\downarrow,\times} \cup \domC_{\ela}^{\uparrow,\times}$ above
change their witnesses,"
Paper uses: none -/
theorem SmallLines.step11 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅' 𝔅'' : Model χ χs A) (a : A)
    (hdown : SmallLines.RewiredAt 𝔅 𝔅' a .below) (hup : SmallLines.RewiredAt 𝔅' 𝔅'' a .above) :
    ∀ δ d, d ∉ 𝔅.side a δ → 𝔅''.wst d ≠ 𝔅.wst d → d ∈ 𝔅.Ccross a δ := by
  exact fun δ d hd hch =>
    (SmallLines.rewired_twice 𝔅 𝔅' 𝔅'' a hdown hup δ d hd hch).1

/-- For models with the same orders, `1`-types and sets `B`, an element that keeps its
witnesses lies in the same sets `C_{a'}^{δ,×}`; so, for the sets not to grow, it is enough to
look at the elements whose witnesses have changed.

Paper: "so it suffices to show that no such~$\eld$ enters
$\domC_{\ela'}^{\downarrow,\times}$ or~$\domC_{\ela'}^{\uparrow,\times}$ for any
$\ela' \neq \ela$."
Paper uses: none -/
theorem SmallLines.step12 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅'' : Model χ χs A) (hsame : SmallLines.Same 𝔅 𝔅'')
    (hB : ∀ a δ η, 𝔅''.B a δ η = 𝔅.B a δ η) (a' : A) (δ : Side) (d : A)
    (hchanged : 𝔅''.wst d ≠ 𝔅.wst d → d ∈ 𝔅''.Ccross a' δ → d ∈ 𝔅.Ccross a' δ) :
    d ∈ 𝔅''.Ccross a' δ → d ∈ 𝔅.Ccross a' δ := by
  by_cases h : 𝔅''.wst d = 𝔅.wst d
  · intro hd
    rw [SmallLines.ccross_iff hsame hB, h] at hd
    exact hd
  · exact hchanged h

/-- Not in the paper: `⪯₂` is a linear order, so a second element `a'` lies strictly below or
strictly above `a`.

Paper uses: none -/
theorem SmallLines.below_or_above {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔅 : Model χ χs A) (a a' : A) (h : a' ≠ a) :
    SmallLines.Far 𝔅 a a' .below ∨ SmallLines.Far 𝔅 a a' .above := by
  exact SmallLines.strict_or (LineFacts.le₂_linear 𝔅) h

/-- Not in the paper: by definition, an element of `C_a^{δ,×}` lies on the side of the line of
`a` opposite to `δ`; the sides are the same in models with the same orders.

Paper uses: none -/
theorem SmallLines.ccross_side {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔅 𝔅'' : Model χ χs A)
    (hsame : SmallLines.Same 𝔅 𝔅'') (a d : A) (δ : Side) (hd : d ∈ 𝔅''.Ccross a δ) :
    d ∈ 𝔅.side a (opp δ) := by
  have h := hd.1
  rwa [SmallLines.side_eq hsame] at h

/-- Not in the paper: a property that holds for a direction and for its opposite holds for
both directions.

Paper uses: none -/
theorem SmallLines.both_sides {P : Side → Prop} (δ₀ : Side) (h : P δ₀) (h' : P (opp δ₀)) :
    ∀ δ, P δ := by
  intro δ
  cases δ₀ <;> cases δ <;> first | exact h | exact h'

/-- If the line of `a'` lies on the side `δ₀` of the line of `a`, then the side `δ₀` of the
line of `a'` is contained in that of `a`, and the opposite side of the line of `a` in that
of `a'`.

Paper: "The elements below the line of~$\ela'$ are among those below the line of~$\ela$,
and the elements above the line of~$\ela$ are among those above the line
of~$\ela'$."
Paper uses: none -/
theorem SmallLines.step13 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a a' : A) (δ₀ : Side) (hfar : SmallLines.Far 𝔅 a a' δ₀) :
    𝔅.side a' δ₀ ⊆ 𝔅.side a δ₀ ∧ 𝔅.side a (opp δ₀) ⊆ 𝔅.side a' (opp δ₀) := by
  have h2 := LineFacts.le₂_linear 𝔅
  cases δ₀
  · refine ⟨fun b hb => h2.trans b a' a hb hfar.1, fun b hb hba' => hb ?_⟩
    exact h2.trans b a' a hba' hfar.1
  · refine ⟨fun b hb hba => hb ?_, fun b hb => h2.trans b a a' hb hfar.1⟩
    exact h2.trans b a a' hba hfar.1

/-- Under the two inclusions of the sides, an element on the side `δ₀` of the line of `a'` that
lies in `B_a` lies in `B_{a'}`, and an element on the opposite side of the line of `a` outside
`B_a` lies outside `B_{a'}`.

Paper: "Hence an element below the line of~$\ela'$ that lies in~$\domB_{\ela}$ lies
in~$\domB_{\ela'}$, and an element above the line of~$\ela$
outside~$\domB_{\ela}$ lies outside~$\domB_{\ela'}$."
Paper uses: none -/
theorem SmallLines.step14 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (𝔅 : Model χ χs A) (a a' : A) (δ₀ : Side)
    (hsides : 𝔅.side a' δ₀ ⊆ 𝔅.side a δ₀ ∧ 𝔅.side a (opp δ₀) ⊆ 𝔅.side a' (opp δ₀)) :
    (∀ x ∈ 𝔅.side a' δ₀, x ∈ 𝔅.Ball a → x ∈ 𝔅.Ball a') ∧
      (∀ x ∈ 𝔅.side a (opp δ₀), x ∉ 𝔅.Ball a → x ∉ 𝔅.Ball a') := by
  constructor
  · rintro x hx ⟨δ, η, α, hα, hxe⟩
    have hxX : x ∈ 𝔅.ofType α (𝔅.side a δ) := by cases η <;> exact hxe.1
    have hδ : δ = δ₀ := by
      by_contra hne
      have hopp : δ = opp δ₀ := by cases δ <;> cases δ₀ <;> simp_all [opp]
      rw [hopp] at hxX
      exact (SmallLines.mem_side_opp 𝔅 a' x δ₀).1 (hsides.2 hxX.1) hx
    subst hδ
    refine ⟨δ, η, α, hα, LineFacts.extremal_anti _ _ η ?_ ⟨hx, hxX.2⟩ hxe⟩
    exact fun b hb => ⟨hsides.1 hb.1, hb.2⟩
  · rintro x hx hxB ⟨δ, η, α, hα, hxe⟩
    have hxX : x ∈ 𝔅.ofType α (𝔅.side a' δ) := by cases η <;> exact hxe.1
    have hδ : δ = opp δ₀ := SmallLines.side_cases 𝔅 a' x δ (opp δ₀) hxX.1 (hsides.2 hx)
    subst hδ
    refine hxB ⟨opp δ₀, η, α, hα, LineFacts.extremal_anti _ _ η ?_ ⟨hx, hxX.2⟩ hxe⟩
    exact fun b hb => ⟨hsides.2 hb.1, hb.2⟩

/-- After the two constructions at `a`, an element off the side `δ` of the line of `a` whose
witnessing set has changed has all its witnesses on the side `δ` in `B_a`.

Paper: "If $\eld$ is above the line of~$\ela$, then its witnesses below the line
of~$\ela'$ now lie in~$\domB_{\ela}$,"
Paper uses: none -/
theorem SmallLines.step15 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅' 𝔅'' : Model χ χs A) (a : A)
    (hdown : SmallLines.RewiredAt 𝔅 𝔅' a .below) (hup : SmallLines.RewiredAt 𝔅' 𝔅'' a .above)
    (δ : Side) (d : A) (hd : d ∉ 𝔅.side a δ) (hch : 𝔅''.wst d ≠ 𝔅.wst d) :
    𝔅''.wst d ∩ 𝔅.side a δ ⊆ 𝔅.Ball a := by
  exact (SmallLines.rewired_twice 𝔅 𝔅' 𝔅'' a hdown hup δ d hd hch).2.1

/-- If all witnesses of `d` on the side `δ₀` of the line of `a` now lie in `B_a`, then its
witnesses on the side `δ₀` of the line of `a'` lie in `B_{a'}`, so `d` is not in
`C_{a'}^{δ₀,×}`.

Paper: "hence in~$\domB_{\ela'}$, and so
$\eld \notin \domC_{\ela'}^{\downarrow,\times}$."
Paper uses: none -/
theorem SmallLines.step16 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅'' : Model χ χs A) (a a' : A) (δ₀ : Side) (d : A)
    (hsame : SmallLines.Same 𝔅 𝔅'') (hB : ∀ a δ η, 𝔅''.B a δ η = 𝔅.B a δ η)
    (hsub : 𝔅.side a' δ₀ ⊆ 𝔅.side a δ₀)
    (hBall : ∀ x ∈ 𝔅.side a' δ₀, x ∈ 𝔅.Ball a → x ∈ 𝔅.Ball a')
    (hnow : 𝔅''.wst d ∩ 𝔅.side a δ₀ ⊆ 𝔅.Ball a) :
    d ∉ 𝔅''.Ccross a' δ₀ := by
  intro hC
  rw [SmallLines.ccross_iff hsame hB] at hC
  obtain ⟨_, v, hv, hvs, hvB⟩ := hC
  exact hvB (hBall v hvs (hnow ⟨hv, hsub hvs⟩))

/-- After the two constructions at `a`, an element off the side `δ` of the line of `a` has kept
its witnesses off the side `δ`.

Paper: "If $\eld$ is below the line of~$\ela$ but above that of~$\ela'$, then only its
witnesses above the line of~$\ela$ changed,"
Paper uses: none -/
theorem SmallLines.step17 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅' 𝔅'' : Model χ χs A) (a : A)
    (hdown : SmallLines.RewiredAt 𝔅 𝔅' a .below) (hup : SmallLines.RewiredAt 𝔅' 𝔅'' a .above)
    (δ : Side) (d : A) (hd : d ∉ 𝔅.side a δ) :
    𝔅''.wst d \ 𝔅.side a δ = 𝔅.wst d \ 𝔅.side a δ := by
  by_cases hch : 𝔅''.wst d = 𝔅.wst d
  · rw [hch]
  · exact (SmallLines.rewired_twice 𝔅 𝔅' 𝔅'' a hdown hup δ d hd hch).2.2

/-- If `d` has kept its witnesses off the opposite side of the line of `a`, then it has kept
its witnesses on the side `δ₀` of the line of `a'`; so if it is in `C_{a'}^{δ₀,×}` now, it was
there before.

Paper: "and these do not matter
for~$\domC_{\ela'}^{\downarrow,\times}$."
Paper uses: none -/
theorem SmallLines.step18 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 𝔅'' : Model χ χs A) (a a' : A) (δ₀ : Side) (d : A)
    (hsame : SmallLines.Same 𝔅 𝔅'') (hB : ∀ a δ η, 𝔅''.B a δ η = 𝔅.B a δ η)
    (hsub : 𝔅.side a' δ₀ ⊆ 𝔅.side a δ₀)
    (honly : 𝔅''.wst d \ 𝔅.side a (opp δ₀) = 𝔅.wst d \ 𝔅.side a (opp δ₀)) :
    d ∈ 𝔅''.Ccross a' δ₀ → d ∈ 𝔅.Ccross a' δ₀ := by
  intro hC
  rw [SmallLines.ccross_iff hsame hB] at hC
  obtain ⟨hds, v, hv, hvs, hvB⟩ := hC
  have hvo : v ∉ 𝔅.side a (opp δ₀) := fun h =>
    (SmallLines.mem_side_opp 𝔅 a v δ₀).1 h (hsub hvs)
  have hv' : v ∈ 𝔅.wst d \ 𝔅.side a (opp δ₀) := by
    rw [← honly]
    exact ⟨hv, hvo⟩
  exact ⟨hds, v, hv'.1, hvs, hvB⟩

/-- If `d` lies on the side `δ₀` of the line of `a'` and had, in `𝔅`, a witness on the opposite
side of the line of `a` outside `B_a`, then this witness lies on the opposite side of the line
of `a'` outside `B_{a'}`, so `d` was in `C_{a'}^{opp δ₀,×}` before.

Paper: "Finally, if $\eld$ is below the line of~$\ela'$ and now lies
in~$\domC_{\ela'}^{\uparrow,\times}$, then it did so before: in~$\strA$, it had
a witness above the line of~$\ela$ outside~$\domB_{\ela}$, hence
outside~$\domB_{\ela'}$."
Paper uses: none -/
theorem SmallLines.step19 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔅 : Model χ χs A) (a a' : A) (δ₀ : Side) (d : A)
    (hd : d ∉ 𝔅.side a' (opp δ₀))
    (hsub : 𝔅.side a (opp δ₀) ⊆ 𝔅.side a' (opp δ₀))
    (hBall : ∀ x ∈ 𝔅.side a (opp δ₀), x ∉ 𝔅.Ball a → x ∉ 𝔅.Ball a')
    (hbefore : d ∈ 𝔅.Ccross a (opp δ₀)) :
    d ∈ 𝔅.Ccross a' (opp δ₀) := by
  obtain ⟨_, v, hv, hvs, hvB⟩ := hbefore
  exact ⟨(SmallLines.mem_side_opp 𝔅 a' d (opp δ₀)).2 hd, v, hv, hsub hvs, hBall v hvs hvB⟩

/-- If every model can be changed, at any element `a`, into one with the same orders and
`1`-types in which both sets `C_a^{δ,×}` have at most `K` elements and no set
`C_{a'}^{δ,×}` with `a' ≠ a` has grown, then treating all elements in turn yields a model in
which all these sets have at most `K` elements.

Paper: "We treat the elements of~$\domA$ one by one, each time in the current model.
Since no step enlarges the sets $\domC_{\ela}^{\delta,\times}$ for the elements
treated before,"
Paper uses: none -/
theorem SmallLines.step20 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} [Finite A] (K : ℕ) (𝔅₀ : Model χ χs A)
    (hone : ∀ (𝔅 : Model χ χs A) (a : A), ∃ 𝔅'' : Model χ χs A, SmallLines.Same 𝔅 𝔅'' ∧
      (∀ δ, (𝔅''.Ccross a δ).ncard ≤ K) ∧
      ∀ a', a' ≠ a → ∀ δ, 𝔅''.Ccross a' δ ⊆ 𝔅.Ccross a' δ) :
    ∃ 𝔅s : Model χ χs A, SmallLines.Same 𝔅₀ 𝔅s ∧ ∀ a δ, (𝔅s.Ccross a δ).ncard ≤ K := by
  classical
  have key : ∀ s : Finset A, ∃ 𝔅s : Model χ χs A, SmallLines.Same 𝔅₀ 𝔅s ∧
      ∀ a ∈ s, ∀ δ, (𝔅s.Ccross a δ).ncard ≤ K := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨𝔅₀, ⟨rfl, fun _ => rfl⟩, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    | insert a s _ ih =>
      obtain ⟨𝔅s, hsame, hb⟩ := ih
      obtain ⟨𝔅'', hsame', hba, hgrow⟩ := hone 𝔅s a
      refine ⟨𝔅'', SmallLines.same_trans hsame hsame', fun a' ha' δ => ?_⟩
      by_cases h : a' = a
      · rw [h]
        exact hba δ
      · have ha's : a' ∈ s := (Finset.mem_insert.mp ha').resolve_left h
        exact le_trans (Set.ncard_le_ncard (hgrow a' h δ) (Set.toFinite _)) (hb a' ha's δ)
  have := Fintype.ofFinite A
  obtain ⟨𝔅s, hsame, hb⟩ := key Finset.univ
  exact ⟨𝔅s, hsame, fun a δ => hb a (Finset.mem_univ a) δ⟩

/--
---
conclusion: Lax238815.SmallLines.small_lines
---
For one element `a`, the witnesses across the line of `a` outside `B_a` are rewired, one by
one, into extremal elements of the same `1`-type, first for `C_a^{↓,×}` and then for
`C_a^{↑,×}`; this bounds both sets and hence the line of `a`, and enlarges no set
`C_{a'}^{δ,×}` of another element. Treating all elements in turn gives the model.
-/
theorem SmallLines {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) :
    Ordered O 𝔄 → 𝔄.Models (scott χ χs) →
    ∃ 𝔄' : Model χ χs A,
      𝔄'.str.ord (.le 1) = 𝔄.ord (.le 1) ∧ 𝔄'.str.ord (.le 2) = 𝔄.ord (.le 2) ∧
      (∀ a, tp1 O (scott χ χs) 𝔄'.str a = tp1 O (scott χ χs) 𝔄 a) ∧
      ∀ a, (𝔄'.lineOf a).dom.ncard ≤ boundL χ χs := by
  intro hord hmod
  -- not in the paper: the sets `C_a` are defined from fixed witnessing sets, so these are
  -- fixed first, as in the paragraph on the lines of a model
  obtain ⟨𝔄₀, h𝔄₀⟩ := Lax238815Proofs.SmallLines.fix_witnesses χ χs 𝔄 hord hmod
  -- paper: "We shrink the model-defined sets C_a^{δ,×} one line after another by rewiring
  -- witnesses into extremal sets, and then check that the sets for other elements do not grow."
  -- Shrinking one line. The construction is carried out for either direction δ; the paper
  -- writes it for δ = ↓.
  have hphase : ∀ (δ : Side) (𝔅 : Model χ χs A) (a : A), ∃ 𝔅' : Model χ χs A,
      Lax238815Proofs.SmallLines.RewiredAt 𝔅 𝔅' a δ ∧
        (𝔅'.Ccross a δ).ncard ≤ (oneTypes O (scott χ χs)).ncard * boundM χ χs := by
    -- paper: "Fix a ∈ A and α ∈ α_φ, and let b_1, …, b_k be the elements of C_a^{↓,×} of
    -- 1-type α."
    intro δ 𝔅 a
    -- not in the paper: α is not fixed here; the rewiring does not depend on it, the d_j of all
    -- 1-types are rewired together (step5), and α is quantified in step1 and summed in step6
    -- paper: "Each of them lies above the line and has a witness below it outside B_a."
    have hb : ∀ (ℭ : Model χ χs A), ∀ b ∈ ℭ.Ccross a δ,
        b ∈ ℭ.side a (opp δ) ∧ (ℭ.wst b ∩ (ℭ.side a δ \ ℭ.Ball a)).Nonempty :=
      fun _ _ hmem => hmem
    -- paper: "We rewire witnesses one by one until at most M of the b_j remain in C_a^{↓,×}."
    -- paper: "The set B_a^↓ has at most 2(m+1)|α_φ| elements, so at most M−1 of the b_j are
    -- witnesses of elements of B_a^↓."
    have hcount : ∀ α : Set (Atom ν κ),
        (Lax238815Proofs.SmallLines.Bside 𝔅 a δ).ncard
            ≤ 2 * (m + 1) * (oneTypes O (scott χ χs)).ncard ∧
          {b | b ∈ 𝔅.Ccross a δ ∧ tp1 O (scott χ χs) 𝔅.str b = α ∧
            ∃ c ∈ Lax238815Proofs.SmallLines.Bside 𝔅 a δ, b ∈ 𝔅.wst c}.ncard + 1
            ≤ boundM χ χs :=
      fun α => Lax238815Proofs.SmallLines.step1 hφ 𝔅 a δ α
    -- paper: "Let d_1, …, d_r be the b_j that are neither such witnesses nor the S_2-successor
    -- of a; we spare the latter since we are about to redefine 2-types, which must not create
    -- or destroy S_2-edges."
    have hD : ∀ (ℭ : Model χ χs A), ∀ d ∈ Lax238815Proofs.SmallLines.D ℭ a δ,
        d ∈ ℭ.Ccross a δ ∧ (∀ c ∈ Lax238815Proofs.SmallLines.Bside ℭ a δ, d ∉ ℭ.wst c) ∧
          ¬ Lax238815Proofs.SmallLines.Spared ℭ a δ d :=
      fun _ _ hmem => hmem
    -- one rewiring, in the current model ℭ
    have hstep : ∀ ℭ : Model χ χs A, ∀ d ∈ Lax238815Proofs.SmallLines.D ℭ a δ,
        ∀ v ∈ ℭ.wst d, v ∈ ℭ.side a δ →
        v ∈ ℭ.Ball a ∨ ∃ ℭ' : Model χ χs A, ∃ e ∈ Lax238815Proofs.SmallLines.Bside ℭ a δ,
          Lax238815Proofs.SmallLines.Same ℭ ℭ' ∧ ℭ'.wst d = insert e (ℭ.wst d \ {v}) ∧
            ∀ b, b ≠ d → ℭ'.wst b = ℭ.wst b := by
      -- paper: "Consider such a d and a witness v of d below the line."
      intro ℭ d hd v hv hvside
      -- paper: "If v ∈ B_a, we leave it alone."
      by_cases hvB : v ∈ ℭ.Ball a
      · exact Or.inl hvB
      · -- paper: "Otherwise, say v ≺₁ d. (The case d ≺₁ v is symmetric, with rightmost instead
        -- of leftmost elements.)"
        -- η = min in the first case and η = max in the second
        obtain ⟨η, hη⟩ : ∃ η, Lax238815Proofs.SmallLines.Beyond ℭ η v d := by
          rcases Lax238815Proofs.SmallLines.left_or_right ℭ d v hv with hlt | hgt
          · exact ⟨.min, hlt⟩
          · exact ⟨.max, hgt⟩
        -- paper: "As v ∉ B_a, the set B_a^{↓,min}(tp(v)) consists of m+1 elements to the left
        -- of v, at most m of which are witnesses of d."
        have h2 := Lax238815Proofs.SmallLines.step2 ℭ a d v δ η hvside hvB
        -- paper: "So we can pick one, say e, that is not, give (d, e) the 2-type of (d, v), and
        -- fix e instead of v as a witness of d."
        obtain ⟨e, he, hed⟩ : ∃ e ∈ Lax238815Proofs.SmallLines.Btype ℭ a δ η
            (tp1 O (scott χ χs) ℭ.str v), e ∉ ℭ.wst d := by
          by_contra hno
          have hall : ∀ e ∈ Lax238815Proofs.SmallLines.Btype ℭ a δ η
              (tp1 O (scott χ χs) ℭ.str v), e ∈ ℭ.wst d :=
            fun e he => not_not.mp fun hed => hno ⟨e, he, hed⟩
          have hle := h2.2.2
          rw [Set.inter_eq_left.mpr hall, h2.1] at hle
          exact Nat.not_succ_le_self m hle
        -- paper: "Notice that this operation is legal: e and v have the same 1-type, both lie
        -- to the left of and below d, and neither is close to d, as d lies above the
        -- S_2-successor of a."
        have hlegal : Lax238815Proofs.SmallLines.Legal ℭ d v e :=
          Lax238815Proofs.SmallLines.step3 ℭ a d v e δ η (hb ℭ d (hD ℭ d hd).1).1
            (hD ℭ d hd).2.2 hvside he (h2.2.1 e he) hη
        -- paper: "So the orders survive, the imposed 2-type was realised before and hence
        -- entails χ, and no witness is lost: e was no witness of d, and d is no witness of
        -- e ∈ B_a^↓ by the choice of the d_j."
        have heB : e ∈ Lax238815Proofs.SmallLines.Bside ℭ a δ := ⟨η, he.1⟩
        have hde : d ∉ ℭ.wst e := (hD ℭ d hd).2.1 e heB
        obtain ⟨ℭ', hsame, hwd, hwo⟩ :=
          Lax238815Proofs.SmallLines.step4 hφ ℭ d v e hv hlegal hed hde
        exact Or.inr ⟨ℭ', e, heB, hsame, hwd, hwo⟩
    -- paper: "Doing so for all d_j and all their witnesses below the line of a, and then for
    -- all α, we obtain 𝔄' ⊨ φ in which |C_a^{↓,×}| ≤ |α_φ| · M."
    obtain ⟨𝔅', h𝔅'⟩ := Lax238815Proofs.SmallLines.step5 𝔅 a δ hstep
    exact ⟨𝔅', h𝔅', Lax238815Proofs.SmallLines.step6 hφ 𝔅 𝔅' a δ h𝔅' fun α => (hcount α).2⟩
  -- paper: "The analogous construction for C_a^{↑,×}, applied to 𝔄' and discounting a from
  -- b_1, …, b_k instead of its successor, yields 𝔄'' ⊨ φ in which both sets C_a^{δ,×} are
  -- bounded as given above."
  have hboth : ∀ (𝔅 : Model χ χs A) (a : A), ∃ 𝔅' 𝔅'' : Model χ χs A,
      Lax238815Proofs.SmallLines.RewiredAt 𝔅 𝔅' a .below ∧
        Lax238815Proofs.SmallLines.RewiredAt 𝔅' 𝔅'' a .above ∧
        ∀ δ, (𝔅''.Ccross a δ).ncard ≤ (oneTypes O (scott χ χs)).ncard * boundM χ χs := by
    intro 𝔅 a
    obtain ⟨𝔅', h𝔅', hc'⟩ := hphase .below 𝔅 a
    obtain ⟨𝔅'', h𝔅'', hc''⟩ := hphase .above 𝔅' a
    exact ⟨𝔅', 𝔅'', h𝔅', h𝔅'', Lax238815Proofs.SmallLines.step7 𝔅' 𝔅'' a _ h𝔅'' hc' hc''⟩
  -- paper: "As also |C_a^{δ,wst}| ≤ m|C_a^{δ,×}|, the line of a in 𝔄'' has at most L elements:
  -- besides C_a, it contains only a, at most two S_2-neighbours, at most m witnesses, and at
  -- most 4(m+1)|α_φ| extremal elements."
  have hsize : ∀ (𝔅 : Model χ χs A) (a : A),
      (∀ δ, (𝔅.Ccross a δ).ncard ≤ (oneTypes O (scott χ χs)).ncard * boundM χ χs) →
      (𝔅.lineOf a).dom.ncard ≤ boundL χ χs :=
    fun 𝔅 a hcross => Lax238815Proofs.SmallLines.step9 hφ 𝔅 a hcross
      fun δ => Lax238815Proofs.SmallLines.step8 𝔅 a δ
  -- paper: "Other exceptional sets do not grow."
  have hgrow : ∀ (𝔅 𝔅' 𝔅'' : Model χ χs A) (a : A),
      Lax238815Proofs.SmallLines.RewiredAt 𝔅 𝔅' a .below →
      Lax238815Proofs.SmallLines.RewiredAt 𝔅' 𝔅'' a .above →
      Lax238815Proofs.SmallLines.Same 𝔅 𝔅'' ∧
        ∀ a', a' ≠ a → ∀ δ, 𝔅''.Ccross a' δ ⊆ 𝔅.Ccross a' δ := by
    intro 𝔅 𝔅' 𝔅'' a hdown hup
    -- paper: "The sets B depend only on 1-types and orders, which have not changed."
    have hsame : Lax238815Proofs.SmallLines.Same 𝔅 𝔅'' :=
      Lax238815Proofs.SmallLines.same_trans hdown.1 hup.1
    have hB : ∀ a δ η, 𝔅''.B a δ η = 𝔅.B a δ η :=
      Lax238815Proofs.SmallLines.step10 𝔅 𝔅'' hsame
    -- paper: "Only the elements d removed from C_a^{↓,×} ∪ C_a^{↑,×} above change their
    -- witnesses, so it suffices to show that no such d enters C_{a'}^{↓,×} or C_{a'}^{↑,×} for
    -- any a' ≠ a."
    have hchg : ∀ δ d, d ∉ 𝔅.side a δ → 𝔅''.wst d ≠ 𝔅.wst d → d ∈ 𝔅.Ccross a δ :=
      Lax238815Proofs.SmallLines.step11 𝔅 𝔅' 𝔅'' a hdown hup
    refine ⟨hsame, ?_⟩
    suffices hsuff : ∀ a', a' ≠ a → ∀ d, 𝔅''.wst d ≠ 𝔅.wst d →
        ∀ δ, d ∈ 𝔅''.Ccross a' δ → d ∈ 𝔅.Ccross a' δ from
      fun a' ha' δ d => Lax238815Proofs.SmallLines.step12 𝔅 𝔅'' hsame hB a' δ d
        fun hd => hsuff a' ha' d hd δ
    intro a' ha' d hd
    -- paper: "Let a' ≺₂ a. (The case a ≺₂ a' is symmetric.)"
    -- δ₀ = ↓ in the first case and δ₀ = ↑ in the second
    obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, Lax238815Proofs.SmallLines.Far 𝔅 a a' δ₀ := by
      rcases Lax238815Proofs.SmallLines.below_or_above 𝔅 a a' ha' with hlt | hgt
      · exact ⟨.below, hlt⟩
      · exact ⟨.above, hgt⟩
    -- paper: "The elements below the line of a' are among those below the line of a, and the
    -- elements above the line of a are among those above the line of a'."
    have hsides : 𝔅.side a' δ₀ ⊆ 𝔅.side a δ₀ ∧ 𝔅.side a (opp δ₀) ⊆ 𝔅.side a' (opp δ₀) :=
      Lax238815Proofs.SmallLines.step13 𝔅 a a' δ₀ hδ₀
    -- paper: "Hence an element below the line of a' that lies in B_a lies in B_{a'}, and an
    -- element above the line of a outside B_a lies outside B_{a'}."
    have hBall : (∀ x ∈ 𝔅.side a' δ₀, x ∈ 𝔅.Ball a → x ∈ 𝔅.Ball a') ∧
        (∀ x ∈ 𝔅.side a (opp δ₀), x ∉ 𝔅.Ball a → x ∉ 𝔅.Ball a') :=
      Lax238815Proofs.SmallLines.step14 𝔅 a a' δ₀ hsides
    -- the two sets C_{a'}^{δ,×} are those for δ₀ and for the opposite direction
    suffices hboth' : (d ∈ 𝔅''.Ccross a' δ₀ → d ∈ 𝔅.Ccross a' δ₀) ∧
        (d ∈ 𝔅''.Ccross a' (opp δ₀) → d ∈ 𝔅.Ccross a' (opp δ₀)) from
      Lax238815Proofs.SmallLines.both_sides δ₀ hboth'.1 hboth'.2
    by_cases h1 : d ∈ 𝔅.side a (opp δ₀)
    · -- paper: "If d is above the line of a, then its witnesses below the line of a' now lie
      -- in B_a, hence in B_{a'}, and so d ∉ C_{a'}^{↓,×}."
      have hnow : 𝔅''.wst d ∩ 𝔅.side a δ₀ ⊆ 𝔅.Ball a :=
        Lax238815Proofs.SmallLines.step15 𝔅 𝔅' 𝔅'' a hdown hup δ₀ d
          ((Lax238815Proofs.SmallLines.mem_side_opp 𝔅 a d δ₀).1 h1) hd
      have h15 : d ∉ 𝔅''.Ccross a' δ₀ :=
        Lax238815Proofs.SmallLines.step16 𝔅 𝔅'' a a' δ₀ d hsame hB hsides.1 hBall.1 hnow
      -- not in the paper: an element of C_{a'}^{↑,×} lies below the line of a', and d lies
      -- above the line of a, hence above that of a'
      have h15' : d ∉ 𝔅''.Ccross a' (opp δ₀) := fun hC =>
        (Lax238815Proofs.SmallLines.mem_side_opp 𝔅 a' d (opp δ₀)).1
          (Lax238815Proofs.SmallLines.ccross_side 𝔅 𝔅'' hsame a' d (opp δ₀) hC) (hsides.2 h1)
      exact ⟨fun hC => absurd hC h15, fun hC => absurd hC h15'⟩
    · by_cases h2 : d ∈ 𝔅.side a' (opp δ₀)
      · -- paper: "If d is below the line of a but above that of a', then only its witnesses
        -- above the line of a changed, and these do not matter for C_{a'}^{↓,×}."
        have honly : 𝔅''.wst d \ 𝔅.side a (opp δ₀) = 𝔅.wst d \ 𝔅.side a (opp δ₀) :=
          Lax238815Proofs.SmallLines.step17 𝔅 𝔅' 𝔅'' a hdown hup (opp δ₀) d h1
        have h16 : d ∈ 𝔅''.Ccross a' δ₀ → d ∈ 𝔅.Ccross a' δ₀ :=
          Lax238815Proofs.SmallLines.step18 𝔅 𝔅'' a a' δ₀ d hsame hB hsides.1 honly
        -- not in the paper: an element of C_{a'}^{↑,×} lies below the line of a', and d lies
        -- above it
        have h16' : d ∉ 𝔅''.Ccross a' (opp δ₀) := fun hC =>
          (Lax238815Proofs.SmallLines.mem_side_opp 𝔅 a' d (opp δ₀)).1
            (Lax238815Proofs.SmallLines.ccross_side 𝔅 𝔅'' hsame a' d (opp δ₀) hC) h2
        exact ⟨h16, fun hC => absurd hC h16'⟩
      · -- paper: "Finally, if d is below the line of a' and now lies in C_{a'}^{↑,×}, then it
        -- did so before: in 𝔄, it had a witness above the line of a outside B_a, hence outside
        -- B_{a'}."
        have hbefore : d ∈ 𝔅.Ccross a (opp δ₀) := hchg (opp δ₀) d h1 hd
        have h17 : d ∈ 𝔅.Ccross a' (opp δ₀) :=
          Lax238815Proofs.SmallLines.step19 𝔅 a a' δ₀ d h2 hsides.2 hBall.2 hbefore
        -- not in the paper: an element of C_{a'}^{↓,×} lies above the line of a', and d lies
        -- below it
        have h17' : d ∉ 𝔅''.Ccross a' δ₀ := fun hC =>
          h2 (Lax238815Proofs.SmallLines.ccross_side 𝔅 𝔅'' hsame a' d δ₀ hC)
        exact ⟨fun hC => absurd hC h17', fun _ => h17⟩
  -- All lines at once.
  -- one line: the two constructions at a, with what the first two parts have shown
  have hone : ∀ (𝔅 : Model χ χs A) (a : A), ∃ 𝔅'' : Model χ χs A,
      Lax238815Proofs.SmallLines.Same 𝔅 𝔅'' ∧
      (∀ δ, (𝔅''.Ccross a δ).ncard ≤ (oneTypes O (scott χ χs)).ncard * boundM χ χs) ∧
      ∀ a', a' ≠ a → ∀ δ, 𝔅''.Ccross a' δ ⊆ 𝔅.Ccross a' δ := by
    intro 𝔅 a
    obtain ⟨𝔅', 𝔅'', hdown, hup, hbound⟩ := hboth 𝔅 a
    exact ⟨𝔅'', (hgrow 𝔅 𝔅' 𝔅'' a hdown hup).1, hbound, (hgrow 𝔅 𝔅' 𝔅'' a hdown hup).2⟩
  -- paper: "We treat the elements of A one by one, each time in the current model."
  -- paper: "Since no step enlarges the sets C_a^{δ,×} for the elements treated before, all
  -- lines of the resulting 𝔄* ⊨ φ have at most L elements, by the same count."
  obtain ⟨𝔄s, hsame, hall⟩ := Lax238815Proofs.SmallLines.step20 _ 𝔄₀ hone
  have hlines : ∀ a, (𝔄s.lineOf a).dom.ncard ≤ boundL χ χs := fun a => hsize 𝔄s a (hall a)
  -- the orders and 1-types have not changed
  refine ⟨𝔄s, ?_, ?_, ?_, hlines⟩
  · rw [hsame.1, h𝔄₀]
  · rw [hsame.1, h𝔄₀]
  · intro a
    rw [hsame.2 a, h𝔄₀]

end Lax238815Proofs
