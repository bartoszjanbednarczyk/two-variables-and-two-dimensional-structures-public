import Mathlib.Tactic
import Lax238815.Shrink
import Lax238815.ThreeConditions
import Lax238815.TypeCount
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Shrinking a model between the confined witnesses

Lemma 3.4: a model `𝔄` of a sentence `φ` in Scott normal form over `{⪯₁, S₂}`, with a set `W`
that contains the bottommost and the topmost element and every remote witness, gives a model
of size at most `|W| · (N₂ + 1)²`. The paper's proof repeats one operation, a *cut*. Between
two `⪯₂`-consecutive members of `W` lie elements `u₁ ≺₂ ⋯ ≺₂ uₙ`; if `n ≥ (N₂ + 1)²`, a
counting argument on *ladders* finds `s < t` such that the pairs `(u_s, u_{s+1})` and
`(u_t, u_{t+1})` have the same `2`-type and `u_{s+1}`, `u_{t+1}` lie on the same side of `u_s`.
Deleting `u_{s+1}, …, u_t` and giving `(u_s, u_{t+1})` the `2`-type of `(u_s, u_{s+1})` yields a
smaller model for which `W` still meets the assumptions. Once no cut is possible, at most
`|W| + (|W| − 1)((N₂ + 1)² − 1)` elements remain.

The paragraph *Finding a cut* is `Shrink.finding_a_cut`, with its ladder argument
`Shrink.ladder`. The paragraphs *Performing the cut* and *Nothing breaks*, from the definition
of `ℭ` to "`ℭ` and `W` meet the assumptions of the lemma", are `Shrink.performing_the_cut`.
The main theorem `Shrink` holds the rest, the opening paragraph included, and repeats the cut
by induction on the number of elements. Only the motivating remarks of the opening paragraph,
from "If `S₂` were the successor of `⪯₁`" to "we show that ladders are short", have no
counterpart: the argument does not use them.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.FixedWitnesses
open Lax238815.ThreeConditions

section

variable {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} {A : Type}

/-! ## Notions of the proof -/

/-- `a ≺₁ b`: the element `a` lies to the left of `b`, and `b` to the right of `a`. -/
def Shrink.Left (𝔄 : Model χ χs A) (a b : A) : Prop :=
  strict (𝔄.str.ord (OrdSym.le 1)) a b

/-- The element `a` lies strictly between `b₁` and `b₂` in the order `⪯₂`. -/
def Shrink.Between (𝔄 : Model χ χs A) (b₁ b₂ a : A) : Prop :=
  strict 𝔄.le₂ b₁ a ∧ strict 𝔄.le₂ a b₂

/-- `b₁ ≺₂ b₂` are `⪯₂`-consecutive members of `W`: both are in `W`, and no member of `W` lies
strictly between them. -/
def Shrink.Consecutive (𝔄 : Model χ χs A) (W : Set A) (b₁ b₂ : A) : Prop :=
  b₁ ∈ W ∧ b₂ ∈ W ∧ strict 𝔄.le₂ b₁ b₂ ∧ ∀ w ∈ W, ¬ Shrink.Between 𝔄 b₁ b₂ w

/-- `u₁ ≺₂ ⋯ ≺₂ uₙ` are the elements strictly between `b₁` and `b₂`. The sequence is a function
on the natural numbers, of which only the values at `1, …, n` matter. -/
def Shrink.Enumerates (𝔄 : Model χ χs A) (b₁ b₂ : A) (n : ℕ) (u : ℕ → A) : Prop :=
  (∀ s t, 1 ≤ s → s < t → t ≤ n → strict 𝔄.le₂ (u s) (u t)) ∧
    ∀ a, Shrink.Between 𝔄 b₁ b₂ a ↔ ∃ s, 1 ≤ s ∧ s ≤ n ∧ u s = a

/-- `τ_s`, the `2`-type of the pair `(u_s, u_{s+1})`. -/
def Shrink.tau (𝔄 : Model χ χs A) (u : ℕ → A) (s : ℕ) : Set (Atom ν κ) :=
  tp2 O (scott χ χs) 𝔄.str (u s) (u (s + 1))

/-- The condition `(†)` for `s` and `t`: the elements `u_{s+1}` and `u_{t+1}` lie on the same
side of `u_s`, both to its left or both to its right. It is stated for any relation `lt` in
place of `≺₁`, so that it can also be read for the reverse of `⪯₁`. -/
def Shrink.Dagger {A : Type} (lt : A → A → Prop) (u : ℕ → A) (s t : ℕ) : Prop :=
  (lt (u (s + 1)) (u s) ∧ lt (u (t + 1)) (u s)) ∨ (lt (u s) (u (s + 1)) ∧ lt (u s) (u (t + 1)))

/-- A strict linear order: irreflexive, transitive, and any two distinct elements are
comparable. -/
def Shrink.StrictLin {A : Type} (lt : A → A → Prop) : Prop :=
  (∀ a, ¬ lt a a) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧ ∀ a b, a ≠ b → lt a b ∨ lt b a

/-- The elements that survive the cut: all but the elements `u` with `a₂ ⪯₂ u ≺₂ c₂`. -/
abbrev Shrink.Kept (𝔄 : Model χ χs A) (a₂ c₂ : A) : Type :=
  {a : A // ¬ (𝔄.le₂ a₂ a ∧ strict 𝔄.le₂ a c₂)}

open Classical in
/-- The structure `ℭ` of the cut. Its domain consists of the elements that survive. A predicate
holds of the pair `(a₁, c₂)` as it holds in `𝔄` of `(a₁, a₂)`, and of `(c₂, a₁)` as it holds in
`𝔄` of `(a₂, a₁)`; on all other tuples it is inherited from `𝔄`. The distinguished relations
are inherited, and `S₂` relates `a₁` to `c₂` in addition. Not in the paper: a structure
interprets every constant symbol; none occurs in the sentence, and one whose value is deleted
is sent to `a₁`. -/
noncomputable def Shrink.cut (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂) :
    Struct ν κ (Shrink.Kept 𝔄 a₂ c₂) where
  rel P l :=
    if l.map Subtype.val = [a₁, c₂] then 𝔄.str.rel P [a₁, a₂]
    else if l.map Subtype.val = [c₂, a₁] then 𝔄.str.rel P [a₂, a₁]
    else 𝔄.str.rel P (l.map Subtype.val)
  const c :=
    if hc : 𝔄.le₂ a₂ (𝔄.str.const c) ∧ strict 𝔄.le₂ (𝔄.str.const c) c₂ then
      ⟨a₁, fun h' => h.2 h'.1⟩
    else ⟨𝔄.str.const c, hc⟩
  ord o a b := 𝔄.str.ord o a.1 b.1 ∨ (o = OrdSym.succ 2 ∧ a.1 = a₁ ∧ b.1 = c₂)

/-! ## Facts that the paper takes for granted -/

/-- The mathlib linear order given by a linear order in the sense of the paper. -/
@[reducible] noncomputable def Shrink.linOrd {A : Type} {le : A → A → Prop} (h : IsLinOrd le) :
    LinearOrder A where
  le := le
  le_refl := h.refl
  le_trans := h.trans
  le_antisymm := h.antisymm
  le_total := h.total
  toDecidableLE := Classical.decRel _

/-- The strict part of a linear order is a strict linear order. -/
theorem Shrink.strictLin_of {A : Type} {le : A → A → Prop} (h : IsLinOrd le) :
    Shrink.StrictLin (strict le) := by
  refine ⟨fun a ha => ha.2 ha.1, fun a b c hab hbc =>
    ⟨h.trans _ _ _ hab.1 hbc.1, fun hca => hab.2 (h.trans _ _ _ hbc.1 hca)⟩, fun a b hne => ?_⟩
  rcases h.total a b with hab | hba
  · exact Or.inl ⟨hab, fun hba => hne (h.antisymm _ _ hab hba)⟩
  · exact Or.inr ⟨hba, fun hab => hne (h.antisymm _ _ hab hba)⟩

/-- `⪯₁` is a distinguished symbol of Section 3. -/
theorem Shrink.le_mem_O : OrdSym.le 1 ∈ O := by simp [O]

/-- `S₂` is a distinguished symbol of Section 3. -/
theorem Shrink.succ_mem_O : OrdSym.succ 2 ∈ O := by simp [O]

/-- The only successor symbol among the distinguished symbols of Section 3 is `S₂`. -/
theorem Shrink.succ_mem_O_iff (i : ℕ) : OrdSym.succ i ∈ O ↔ i = 2 := by simp [O]

/-- The only order symbol among the distinguished symbols of Section 3 is `⪯₁`. -/
theorem Shrink.le_mem_O_iff (i : ℕ) : OrdSym.le i ∈ O ↔ i = 1 := by simp [O]

/-- `⪯₁` is a linear order in a model. -/
theorem Shrink.le₁_linear (𝔄 : Model χ χs A) : IsLinOrd (𝔄.str.ord (OrdSym.le 1)) :=
  𝔄.ordered.1 1 Shrink.le_mem_O

/-- A finite set in a linear order is listed in increasing order as `f 1 < ⋯ < f |S|`. -/
theorem Shrink.exists_enum {α : Type} [LinearOrder α] [Nonempty α] (S : Set α)
    (hS : S.Finite) :
    ∃ f : ℕ → α, (∀ i j, 1 ≤ i → i < j → j ≤ S.ncard → f i < f j) ∧
      ∀ a, a ∈ S ↔ ∃ i, 1 ≤ i ∧ i ≤ S.ncard ∧ f i = a := by
  classical
  obtain ⟨d⟩ := ‹Nonempty α›
  have hcard : hS.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  refine ⟨fun i => if h : 1 ≤ i ∧ i ≤ S.ncard then
    hS.toFinset.orderEmbOfFin hcard ⟨i - 1, by omega⟩ else d, ?_, ?_⟩
  · intro i j hi hij hj
    simp only [dif_pos (show 1 ≤ i ∧ i ≤ S.ncard from ⟨hi, by omega⟩),
      dif_pos (show 1 ≤ j ∧ j ≤ S.ncard from ⟨by omega, hj⟩)]
    apply (hS.toFinset.orderEmbOfFin hcard).strictMono
    rw [Fin.mk_lt_mk]
    omega
  · intro a
    constructor
    · intro ha
      have hmem : a ∈ Set.range (hS.toFinset.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        simpa using ha
      obtain ⟨⟨k, hk⟩, rfl⟩ := hmem
      refine ⟨k + 1, by omega, by omega, ?_⟩
      simp only [dif_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ S.ncard from ⟨by omega, by omega⟩)]
      rfl
    · rintro ⟨i, hi, hi', rfl⟩
      simp only [dif_pos (show 1 ≤ i ∧ i ≤ S.ncard from ⟨hi, hi'⟩)]
      exact (Set.Finite.mem_toFinset hS).mp
        (Finset.orderEmbOfFin_mem hS.toFinset hcard ⟨i - 1, by omega⟩)

/-! ### Atoms, renamings of variables and types -/

/-- A term with its variables renamed. -/
def Shrink.renT (ρ : Var → Var) : Term κ → Term κ
  | .var v => .var (ρ v)
  | .const c => .const c

/-- An atom with its variables renamed. -/
def Shrink.renA (ρ : Var → Var) : Atom ν κ → Atom ν κ
  | .eq s t => .eq (Shrink.renT ρ s) (Shrink.renT ρ t)
  | .ord o s t => .ord o (Shrink.renT ρ s) (Shrink.renT ρ t)
  | .rel P ts => .rel P (ts.map (Shrink.renT ρ))

/-- The value of a renamed term is the value of the term under the composed assignment. -/
theorem Shrink.val_renT {B : Type} (𝔅 : Struct ν κ B) (g : Var → B) (ρ : Var → Var)
    (t : Term κ) : 𝔅.val g (Shrink.renT ρ t) = 𝔅.val (g ∘ ρ) t := by
  cases t <;> rfl

/-- A renamed atom holds exactly when the atom holds under the composed assignment. -/
theorem Shrink.holds_renA {B : Type} (𝔅 : Struct ν κ B) (g : Var → B) (ρ : Var → Var)
    (α : Atom ν κ) : 𝔅.HoldsAtom g (Shrink.renA ρ α) ↔ 𝔅.HoldsAtom (g ∘ ρ) α := by
  cases α with
  | eq s t => simp only [Shrink.renA, Struct.HoldsAtom, Shrink.val_renT]
  | ord o s t => simp only [Shrink.renA, Struct.HoldsAtom, Shrink.val_renT]
  | rel P ts =>
    simp only [Shrink.renA, Struct.HoldsAtom, List.map_map]
    have : (𝔅.val g ∘ Shrink.renT ρ) = 𝔅.val (g ∘ ρ) := by
      funext t
      exact Shrink.val_renT 𝔅 g ρ t
    rw [this]

/-- The terms of a renamed atom are the renamed terms of the atom. -/
theorem Shrink.terms_renA (ρ : Var → Var) (α : Atom ν κ) :
    (Shrink.renA ρ α).terms = α.terms.map (Shrink.renT ρ) := by
  cases α <;> simp [Shrink.renA, Atom.terms]

/-- Renaming the variables of an atom over the signature gives an atom over the signature. -/
theorem Shrink.renA_mem_sigAtoms (φ : Formula ν κ) (ρ : Var → Var) (V V' : Set Var)
    (hρ : ∀ v ∈ V, ρ v ∈ V') (α : Atom ν κ) (hα : α ∈ sigAtoms O φ V) :
    Shrink.renA ρ α ∈ sigAtoms O φ V' := by
  obtain ⟨h1, h2, h3⟩ := hα
  refine ⟨?_, ?_, ?_⟩
  · cases α with
    | eq s t => trivial
    | ord o s t => exact h1
    | rel P ts =>
      show (P, (ts.map (Shrink.renT ρ)).length) ∈ φ.preds
      rw [List.length_map]
      exact h1
  · rintro c ⟨t, ht, hc⟩
    rw [Shrink.terms_renA, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    cases t' with
    | var v => exact absurd hc (Set.notMem_empty c)
    | const c' => exact h2 ⟨_, ht', hc⟩
  · rintro v ⟨t, ht, hv⟩
    rw [Shrink.terms_renA, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    cases t' with
    | var w =>
      have hw : w ∈ α.vars := ⟨_, ht', rfl⟩
      have hv' : v = ρ w := hv
      rw [hv']
      exact hρ w (h3 hw)
    | const c' => exact absurd hv (Set.notMem_empty v)

/-- The truth of an atom depends only on the values of its variables. -/
theorem Shrink.holdsAtom_congr {B : Type} (𝔅 : Struct ν κ B) (g g' : Var → B) (α : Atom ν κ)
    (h : ∀ v ∈ α.vars, g v = g' v) : 𝔅.HoldsAtom g α ↔ 𝔅.HoldsAtom g' α := by
  have hval : ∀ t ∈ α.terms, 𝔅.val g t = 𝔅.val g' t := by
    intro t ht
    cases t with
    | var v => exact h v ⟨_, ht, rfl⟩
    | const c => rfl
  cases α with
  | eq s t =>
    simp only [Struct.HoldsAtom]
    rw [hval s (by simp [Atom.terms]), hval t (by simp [Atom.terms])]
  | ord o s t =>
    simp only [Struct.HoldsAtom]
    rw [hval s (by simp [Atom.terms]), hval t (by simp [Atom.terms])]
  | rel P ts =>
    simp only [Struct.HoldsAtom]
    have hmap : ts.map (𝔅.val g) = ts.map (𝔅.val g') := List.map_congr_left hval
    rw [hmap]

/-- An atom over a signature without constants has only variables as terms. -/
theorem Shrink.terms_var (φ : Formula ν κ) (hc : φ.consts = ∅) (V : Set Var) (α : Atom ν κ)
    (hα : α ∈ sigAtoms O φ V) : ∀ t ∈ α.terms, ∃ v, t = Term.var v := by
  intro t ht
  cases t with
  | var v => exact ⟨v, rfl⟩
  | const c =>
    have : c ∈ φ.consts := hα.2.1 ⟨_, ht, rfl⟩
    rw [hc] at this
    exact absurd this (Set.notMem_empty c)

/-- The distinguished symbols of a sentence in Scott normal form are in `O`. -/
theorem Shrink.ordSyms_subset (hφ : IsNormalForm O χ χs) : (scott χ χs).ordSyms ⊆ O :=
  hφ.2.2.1.1.2

/-- A sentence in Scott normal form has no constants. -/
theorem Shrink.consts_empty (hφ : IsNormalForm O χ χs) : (scott χ χs).consts = ∅ :=
  hφ.2.2.2.1

/-- The atom `o(v, w)` for a distinguished symbol `o ∈ O` is an atom over the signature. -/
theorem Shrink.ord_mem_sigAtoms (φ : Formula ν κ) (o : OrdSym) (ho : o ∈ O) (v w : Var)
    (V : Set Var) (hv : v ∈ V) (hw : w ∈ V) :
    (Atom.ord o (Term.var v) (Term.var w) : Atom ν κ) ∈ sigAtoms O φ V := by
  refine ⟨ho, ?_, ?_⟩
  · rintro c ⟨t, ht, hc⟩
    simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact absurd hc (Set.notMem_empty c)
  · rintro u ⟨t, ht, hu⟩
    simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (show u = v from hu) ▸ hv
    · exact (show u = w from hu) ▸ hw

/-- One inclusion of `Shrink.tp2_swap`. -/
theorem Shrink.tp2_swap_subset (φ : Formula ν κ) {B C : Type} (𝔅 : Struct ν κ B)
    (ℭ : Struct ν κ C) (a b : B) (c d : C) (h : tp2 O φ 𝔅 a b = tp2 O φ ℭ c d) :
    tp2 O φ 𝔅 b a ⊆ tp2 O φ ℭ d c := by
  rintro α ⟨hs, hh⟩
  have hmem : Shrink.renA Lax238815.QuantifierElimination.other α ∈
      tp2 O φ 𝔅 a b := by
    refine ⟨Shrink.renA_mem_sigAtoms φ _ _ _ (fun _ _ => Set.mem_univ _) α hs, ?_⟩
    rw [Shrink.holds_renA, FormulaFacts.asg_comp_other]
    exact hh
  rw [h] at hmem
  refine ⟨hs, ?_⟩
  have := hmem.2
  rw [Shrink.holds_renA, FormulaFacts.asg_comp_other] at this
  exact this

/-- Not in the paper: the numbers `N₂`, `p` and `q` of the proof count the elements of the
finite set `β_φ`. The set is finite by the observation on the number of types, which the setup
of Section 3 recalls ("both exponential in `|φ|`").

Paper uses: Lax238815.TypeCount.type_count -/
theorem Shrink.twoTypes_finite (hφ : IsNormalForm O χ χs) :
    (twoTypes O (scott χ χs)).Finite := by
  obtain ⟨c, hc⟩ := Lax238815.TypeCount.type_count O
    (show ({OrdSym.le 1, OrdSym.succ 2} : Set OrdSym).Finite from
      (Set.finite_singleton _).insert _)
  exact (hc (scott χ χs) ⟨m, χ, χs, hφ, rfl⟩).2.2.1

/-- Not in the paper: `≺₁` is a strict linear order, as `⪯₁` is a linear order in the ordered
structure `𝔄`.

Paper uses: none -/
theorem Shrink.strictLin_left (𝔄 : Model χ χs A) : Shrink.StrictLin (Shrink.Left 𝔄) := by
  exact Shrink.strictLin_of (Shrink.le₁_linear 𝔄)

/-- Not in the paper: the reverse of a strict linear order is a strict linear order.

Paper uses: none -/
theorem Shrink.strictLin_reverse {A : Type} {lt : A → A → Prop} (h : Shrink.StrictLin lt) :
    Shrink.StrictLin fun a b => lt b a := by
  exact ⟨h.1, fun a b c hab hbc => h.2.1 _ _ _ hbc hab, fun a b hne => (h.2.2 a b hne).symm⟩

/-- Not in the paper: the `2`-type of two distinct elements `a, b` of `𝔄` belongs to `β_φ`, and
it places `y` to the right (to the left) of `x` exactly when `b` lies to the right (to the
left) of `a`.

Paper uses: none -/
theorem Shrink.realised_type [Finite A] (𝔄 : Model χ χs A) (a b : A) (hab : a ≠ b) :
    tp2 O (scott χ χs) 𝔄.str a b ∈ twoTypes O (scott χ χs) ∧
      (PlacesRight (tp2 O (scott χ χs) 𝔄.str a b) ↔ Shrink.Left 𝔄 a b) ∧
      (PlacesLeft (tp2 O (scott χ χs) 𝔄.str a b) ↔ Shrink.Left 𝔄 b a) := by
  have hlin : IsLinOrd (𝔄.str.ord (OrdSym.le 1)) := Shrink.le₁_linear 𝔄
  have hA : Nonempty A := ⟨a⟩
  refine ⟨⟨A, inferInstance, inferInstance, 𝔄.str, a, b, 𝔄.ordered, hab, rfl⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨_, hle⟩
      exact ⟨hle, fun hba => hab (hlin.antisymm _ _ hle hba)⟩
    · intro h
      exact ⟨Shrink.ord_mem_sigAtoms _ _ Shrink.le_mem_O _ _ _ (Set.mem_univ _)
        (Set.mem_univ _), h.1⟩
  · constructor
    · rintro ⟨_, hle⟩
      exact ⟨hle, fun hba => hab (hlin.antisymm _ _ hba hle)⟩
    · intro h
      exact ⟨Shrink.ord_mem_sigAtoms _ _ Shrink.le_mem_O _ _ _ (Set.mem_univ _)
        (Set.mem_univ _), h.1⟩

/-- Not in the paper: `N₂ ≥ 1` as soon as the model has two distinct elements, since their pair
realises a `2`-type. The last, strict inequality of the paper's counting needs it.

Paper uses: none -/
theorem Shrink.one_le_N₂ [Finite A] (𝔄 : Model χ χs A)
    (hfin : (twoTypes O (scott χ χs)).Finite) (a b : A) (hab : a ≠ b) :
    1 ≤ N₂ (scott χ χs) := by
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨_, (Shrink.realised_type 𝔄 a b hab).1⟩)

/-- Not in the paper: the paper identifies a type with the conjunction of its literals. A
`2`-type over the signature of `φ` decides the quantifier-free formulas `χ` and `χ₁, …, χₘ`:
two pairs with the same `2`-type, possibly in different structures, satisfy the same ones.

Paper uses: none -/
theorem Shrink.type_decides (hφ : IsNormalForm O χ χs) {B C : Type} (𝔅 : Struct ν κ B)
    (ℭ : Struct ν κ C) (a b : B) (c d : C)
    (h : tp2 O (scott χ χs) 𝔅 a b = tp2 O (scott χ χs) ℭ c d) :
    (𝔅.Sat (asg a b) χ ↔ ℭ.Sat (asg c d) χ) ∧
      ∀ i, 𝔅.Sat (asg a b) (χs i) ↔ ℭ.Sat (asg c d) (χs i) := by
  have key : ∀ ψ : Formula ν κ, ψ.QuantifierFree → ψ.atoms ⊆ (scott χ χs).atoms →
      (𝔅.Sat (asg a b) ψ ↔ ℭ.Sat (asg c d) ψ) := by
    intro ψ hψ hsub
    refine FormulaFacts.qf_sat_congr 𝔅 ℭ _ _ ψ hψ fun α hα => ?_
    have hsig : α ∈ sigAtoms O (scott χ χs) Set.univ :=
      FormulaFacts.atom_in_sig (Shrink.ordSyms_subset hφ) (hsub hα)
    have hiff : α ∈ tp2 O (scott χ χs) 𝔅 a b ↔ α ∈ tp2 O (scott χ χs) ℭ c d := by rw [h]
    exact ⟨fun hh => (hiff.mp ⟨hsig, hh⟩).2, fun hh => (hiff.mpr ⟨hsig, hh⟩).2⟩
  exact ⟨key χ hφ.1 (FormulaFacts.atoms_chi χ χs),
    fun i => key (χs i) (hφ.2.1 i) (FormulaFacts.atoms_chis χ χs i)⟩

/-- Not in the paper: likewise, a `1`-type decides `χ(x, x)`.

Paper uses: none -/
theorem Shrink.type_decides_one (hφ : IsNormalForm O χ χs) {B C : Type} (𝔅 : Struct ν κ B)
    (ℭ : Struct ν κ C) (a : B) (c : C)
    (h : tp1 O (scott χ χs) 𝔅 a = tp1 O (scott χ χs) ℭ c) :
    𝔅.Sat (asg a a) χ ↔ ℭ.Sat (asg c c) χ := by
  refine FormulaFacts.qf_sat_congr 𝔅 ℭ _ _ χ hφ.1 fun α hα => ?_
  have hsig : Shrink.renA (fun _ => Var.x) α ∈ sigAtoms O (scott χ χs) {Var.x} :=
    Shrink.renA_mem_sigAtoms _ _ Set.univ {Var.x} (fun _ _ => Set.mem_singleton _) α
      (FormulaFacts.atom_in_sig (Shrink.ordSyms_subset hφ) (FormulaFacts.atoms_chi χ χs hα))
  have hiff : Shrink.renA (fun _ => Var.x) α ∈ tp1 O (scott χ χs) 𝔅 a ↔
      Shrink.renA (fun _ => Var.x) α ∈ tp1 O (scott χ χs) ℭ c := by rw [h]
  have h𝔅 : asg a a ∘ (fun _ => Var.x) = asg a a := by
    funext v
    cases v <;> rfl
  have hℭ : asg c c ∘ (fun _ => Var.x) = asg c c := by
    funext v
    cases v <;> rfl
  constructor
  · intro hh
    have := (hiff.mp ⟨hsig, by rw [Shrink.holds_renA, h𝔅]; exact hh⟩).2
    rw [Shrink.holds_renA, hℭ] at this
    exact this
  · intro hh
    have := (hiff.mpr ⟨hsig, by rw [Shrink.holds_renA, hℭ]; exact hh⟩).2
    rw [Shrink.holds_renA, h𝔅] at this
    exact this

/-- Not in the paper: if `(a, b)` and `(c, d)` have the same `2`-type, then so have `(b, a)`
and `(d, c)`. The paper uses a `2`-type of a pair also for the pair read backwards.

Paper uses: none -/
theorem Shrink.tp2_swap (φ : Formula ν κ) {B C : Type} (𝔅 : Struct ν κ B) (ℭ : Struct ν κ C)
    (a b : B) (c d : C) (h : tp2 O φ 𝔅 a b = tp2 O φ ℭ c d) :
    tp2 O φ 𝔅 b a = tp2 O φ ℭ d c := by
  exact Set.Subset.antisymm (Shrink.tp2_swap_subset φ 𝔅 ℭ a b c d h)
    (Shrink.tp2_swap_subset φ ℭ 𝔅 c d a b h.symm)

/-- Not in the paper: in the stretch `u₁ ≺₂ ⋯ ≺₂ uₙ` between two `⪯₂`-consecutive members of
`W`, each `u_{s+1}` sits directly above `u_s`, we have `u_{s+1} ⪯₂ u_t` for `s < t`, and no
element from `u_s` to `u_{t+1}` is in `W`. The paper uses these facts where it performs the
cut.

Paper uses: none -/
theorem Shrink.stretch_facts (𝔄 : Model χ χs A) (W : Set A) (b₁ b₂ : A) (n : ℕ) (u : ℕ → A)
    (hb : Shrink.Consecutive 𝔄 W b₁ b₂) (hu : Shrink.Enumerates 𝔄 b₁ b₂ n u) (s t : ℕ)
    (hs : 1 ≤ s) (hst : s < t) (htn : t < n) :
    succOf 𝔄.le₂ (u s) (u (s + 1)) ∧ succOf 𝔄.le₂ (u t) (u (t + 1)) ∧
      𝔄.le₂ (u (s + 1)) (u t) ∧ ∀ a, 𝔄.le₂ (u s) a → 𝔄.le₂ a (u (t + 1)) → a ∉ W := by
  let _i : LinearOrder A := Shrink.linOrd 𝔄.le₂_linear
  obtain ⟨_, _, _, hbW⟩ := hb
  obtain ⟨hmono, hbet⟩ := hu
  have hmono' : ∀ s t, 1 ≤ s → s < t → t ≤ n → u s < u t := hmono
  have hbet' : ∀ a, (b₁ < a ∧ a < b₂) ↔ ∃ s, 1 ≤ s ∧ s ≤ n ∧ u s = a := hbet
  have hidx : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → u i < u j → i < j := by
    intro i j _ hin hj _ hlt
    by_contra hcon
    rcases Nat.eq_or_lt_of_le (not_lt.mp hcon) with h | h
    · subst h
      exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hmono' j i hj h hin)
  have hsucc : ∀ s, 1 ≤ s → s < n → succOf 𝔄.le₂ (u s) (u (s + 1)) := by
    intro s hs hsn
    refine ⟨hmono' s (s + 1) hs (by omega) (by omega), ?_⟩
    rintro ⟨c, hc1, hc2⟩
    have hc1' : u s < c := hc1
    have hc2' : c < u (s + 1) := hc2
    have hbs := (hbet' (u s)).mpr ⟨s, hs, by omega, rfl⟩
    have hbs1 := (hbet' (u (s + 1))).mpr ⟨s + 1, by omega, by omega, rfl⟩
    obtain ⟨j, hj, hjn, rfl⟩ := (hbet' c).mp ⟨by order, by order⟩
    have h1 := hidx s j hs (by omega) hj hjn hc1'
    have h2 := hidx j (s + 1) hj hjn (by omega) (by omega) hc2'
    omega
  refine ⟨hsucc s hs (by omega), hsucc t (by omega) htn, ?_, ?_⟩
  · rcases Nat.eq_or_lt_of_le (show s + 1 ≤ t by omega) with h | h
    · rw [h]
      exact 𝔄.le₂_linear.refl _
    · exact (hmono' (s + 1) t (by omega) h (by omega)).le
  · intro a ha1 ha2 haW
    have ha1' : u s ≤ a := ha1
    have ha2' : a ≤ u (t + 1) := ha2
    have hbs := (hbet' (u s)).mpr ⟨s, hs, by omega, rfl⟩
    have hbt := (hbet' (u (t + 1))).mpr ⟨t + 1, by omega, by omega, rfl⟩
    exact hbW a haW ⟨(by order : b₁ < a), (by order : a < b₂)⟩

/-! ## The first sentence of the proof -/

/-- Paper: "As $\rmW$ contains the bottommost and the topmost element, every element
outside~$\rmW$ lies strictly between two $\lesseq_2$-consecutive members of~$\rmW$."

Paper uses: none -/
theorem Shrink.step1 [Finite A] (𝔄 : Model χ χs A) (W : Set A)
    (hbot : ∀ b, 𝔄.Bottommost b → b ∈ W) (htop : ∀ b, 𝔄.Topmost b → b ∈ W) :
    ∀ a, a ∉ W → ∃ b₁ b₂, Shrink.Consecutive 𝔄 W b₁ b₂ ∧ Shrink.Between 𝔄 b₁ b₂ a := by
  classical
  let _i : LinearOrder A := Shrink.linOrd 𝔄.le₂_linear
  intro a ha
  have hA : Nonempty A := ⟨a⟩
  have _f : Fintype A := Fintype.ofFinite A
  obtain ⟨bot, hbot'⟩ : ∃ b : A, ∀ c, b ≤ c := Finite.exists_min (fun c : A => c)
  obtain ⟨top, htop'⟩ : ∃ b : A, ∀ c, c ≤ b := Finite.exists_max (fun c : A => c)
  have hbotW : bot ∈ W := hbot bot hbot'
  have htopW : top ∈ W := htop top htop'
  obtain ⟨b₁, hb₁, hb₁max⟩ :=
    (Finset.univ.filter (fun w => w ∈ W ∧ w < a)).exists_max_image id
      ⟨bot, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbotW,
        lt_of_le_of_ne (hbot' a) (fun e => ha (e ▸ hbotW))⟩⟩
  obtain ⟨b₂, hb₂, hb₂min⟩ :=
    (Finset.univ.filter (fun w => w ∈ W ∧ a < w)).exists_min_image id
      ⟨top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htopW,
        lt_of_le_of_ne (htop' a) (fun e => ha (e ▸ htopW))⟩⟩
  have hb₁' := (Finset.mem_filter.mp hb₁).2
  have hb₂' := (Finset.mem_filter.mp hb₂).2
  refine ⟨b₁, b₂, ⟨hb₁'.1, hb₂'.1, lt_trans hb₁'.2 hb₂'.2, ?_⟩, hb₁'.2, hb₂'.2⟩
  rintro w hw ⟨hw1, hw2⟩
  have hw1' : b₁ < w := hw1
  have hw2' : w < b₂ := hw2
  rcases lt_trichotomy w a with h | h | h
  · exact absurd (hb₁max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩))
      (not_le.mpr hw1')
  · exact ha (h ▸ hw)
  · exact absurd (hb₂min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩))
      (not_le.mpr hw2')

/-! ## Finding a cut -/

/-- Paper: "Let $\beta$ be a $2$-type placing $\vary$ to the right of~$\varx$, and let
$t_1 < \cdots < t_r$ be the indices~$s$ with $\tau_s = \beta$."

The indices `s` with `1 ≤ s < n` and `τ_s = β` are listed as `t₁ < ⋯ < t_r`.

Paper uses: none -/
theorem Shrink.step2 {T : Type} (n : ℕ) (τ : ℕ → T) (β : T) :
    ∃ (r : ℕ) (t : ℕ → ℕ), (∀ i j, 1 ≤ i → i < j → j ≤ r → t i < t j) ∧
      (∀ i, 1 ≤ i → i ≤ r → 1 ≤ t i ∧ t i < n ∧ τ (t i) = β) ∧
      {s | 1 ≤ s ∧ s < n ∧ τ s = β}.ncard = r := by
  obtain ⟨t, ht, hmem⟩ := Shrink.exists_enum {s | 1 ≤ s ∧ s < n ∧ τ s = β}
    ((Set.finite_lt_nat n).subset fun s hs => hs.2.1)
  exact ⟨_, t, ht, fun i hi hir => (hmem (t i)).mpr ⟨i, hi, hir, rfl⟩, rfl⟩

/-- Paper: "Let $s_i < t_{i+1}$ be the largest index such that $\elu_{s_i}$ lies to the
right of~$\elu_{t_i}$; as $t_i{+}1$ qualifies, $s_i > t_i$."

Paper uses: none -/
theorem Shrink.step3 {A : Type} (lt : A → A → Prop) (u : ℕ → A) (t : ℕ → ℕ) (r : ℕ)
    (hq : ∀ i, 1 ≤ i → i < r → t i + 1 < t (i + 1) ∧ lt (u (t i)) (u (t i + 1))) :
    ∃ s : ℕ → ℕ, ∀ i, 1 ≤ i → i < r →
      t i < s i ∧ s i < t (i + 1) ∧ lt (u (t i)) (u (s i)) ∧
        ∀ k, s i < k → k < t (i + 1) → ¬ lt (u (t i)) (u k) := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun k => lt (u (t i)) (u k)) (t (i + 1) - 1), ?_⟩
  intro i hi hir
  dsimp only
  obtain ⟨h1, h2⟩ := hq i hi hir
  have hle : t i + 1 ≤ t (i + 1) - 1 := by omega
  have hspec : lt (u (t i))
      (u (Nat.findGreatest (fun k => lt (u (t i)) (u k)) (t (i + 1) - 1))) :=
    Nat.findGreatest_spec (P := fun k => lt (u (t i)) (u k)) hle h2
  have hge : t i + 1 ≤ Nat.findGreatest (fun k => lt (u (t i)) (u k)) (t (i + 1) - 1) :=
    Nat.le_findGreatest hle h2
  have hle' : Nat.findGreatest (fun k => lt (u (t i)) (u k)) (t (i + 1) - 1) ≤
      t (i + 1) - 1 := Nat.findGreatest_le _
  refine ⟨by omega, by omega, hspec, fun k hk hk' hlt' => ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun k => lt (u (t i)) (u k)) hk (by omega) hlt'

/-- Paper: "So $\beta$ is taken by at most $q{+}1$ of the~$\tau_s$."

The `r − 1` types `τ_{s_1}, …, τ_{s_{r−1}}` are pairwise distinct members of a set `Q` of `q`
elements, so `r ≤ q + 1`.

Paper uses: none -/
theorem Shrink.step4 {T : Type} (Q : Set T) (hQ : Q.Finite) (f : ℕ → T) (r : ℕ)
    (hf : ∀ i, 1 ≤ i → i < r → f i ∈ Q)
    (hne : ∀ i j, 1 ≤ i → i < j → j < r → f i ≠ f j) :
    r ≤ Q.ncard + 1 := by
  have h : (Finset.Ico 1 r).card ≤ Q.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_ hQ
    · intro i hi
      have hi' := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
      exact hf i hi'.1 hi'.2
    · intro i hi j hj hij
      have hi' := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · exact hne i j hi'.1 h hj'.2 hij
      · exact hne j i hj'.1 h hi'.2 hij.symm
  rw [Nat.card_Ico] at h
  omega

/-- The ladder argument of the paragraph *Finding a cut*, from "Let `β` be a `2`-type placing
`y` to the right of `x`" to "So `β` is taken by at most `q + 1` of the `τ_s`". Suppose that no
`s < t` satisfies `τ_s = τ_t` and `(†)`, and that every pair `(u_s, u_{s+1})` with `τ_s = β`
goes to the right. Then `β` is taken by at most `|Q| + 1` of the `τ_s`, for any finite set `Q`
that contains the `τ_s` of all pairs going to the left.

It is stated for an arbitrary strict linear order `lt` in place of `≺₁` and for arbitrary
values `τ_s`, so that the paper's "Symmetrically (reverse `⪯₁`)" is this theorem for the
reverse order.

Paper uses: none -/
theorem Shrink.ladder {A T : Type} (lt : A → A → Prop) (hlt : Shrink.StrictLin lt)
    (u : ℕ → A) (n : ℕ) (hu : ∀ s t, 1 ≤ s → s < t → t ≤ n → u s ≠ u t) (τ : ℕ → T)
    (hno : ¬ ∃ s t, 1 ≤ s ∧ s < t ∧ t < n ∧ τ s = τ t ∧ Shrink.Dagger lt u s t)
    (β : T) (hβ : ∀ s, 1 ≤ s → s < n → τ s = β → lt (u s) (u (s + 1)))
    (Q : Set T) (hQfin : Q.Finite)
    (hQ : ∀ s, 1 ≤ s → s < n → lt (u (s + 1)) (u s) → τ s ∈ Q) :
    {s | 1 ≤ s ∧ s < n ∧ τ s = β}.ncard ≤ Q.ncard + 1 := by
  -- paper: "Let β be a 2-type placing y to the right of x, and let t_1 < ⋯ < t_r be the
  -- indices s with τ_s = β."
  obtain ⟨r, t, ht, hmem, hr⟩ := Shrink.step2 n τ β
  -- the indices t_i increase weakly as well
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ r → t i ≤ t j := by
    intro i j hi hij hj
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact (ht i j hi h hj).le
    · exact h ▸ le_refl (t i)
  -- paper: "For all i < j, as τ_{t_i} = τ_{t_j}, we see that (†) fails for t_i and t_j."
  have hfail : ∀ i j, 1 ≤ i → i < j → j ≤ r → ¬ Shrink.Dagger lt u (t i) (t j) := by
    intro i j hi hij hj hd
    exact hno ⟨t i, t j, (hmem i hi (hij.le.trans hj)).1, ht i j hi hij hj,
      (hmem j (hi.trans hij.le) hj).2.1,
      (hmem i hi (hij.le.trans hj)).2.2.trans (hmem j (hi.trans hij.le) hj).2.2.symm, hd⟩
  -- paper: "Since u_{t_i+1} lies to the right of u_{t_i}, the element u_{t_j+1} lies to its
  -- left."
  have hright : ∀ i, 1 ≤ i → i ≤ r → lt (u (t i)) (u (t i + 1)) :=
    fun i hi hir => hβ (t i) (hmem i hi hir).1 (hmem i hi hir).2.1 (hmem i hi hir).2.2
  have hleft : ∀ i j, 1 ≤ i → i < j → j ≤ r → lt (u (t j + 1)) (u (t i)) := by
    intro i j hi hij hj
    rcases hlt.2.2 (u (t i)) (u (t j + 1))
      (hu (t i) (t j + 1) (hmem i hi (hij.le.trans hj)).1
        (Nat.lt_succ_of_lt (ht i j hi hij hj))
        (Nat.succ_le_of_lt (hmem j (hi.trans hij.le) hj).2.1)) with h | h
    · exact (hfail i j hi hij hj (Or.inr ⟨hright i hi (hij.le.trans hj), h⟩)).elim
    · exact h
  -- paper: "Thus, as in the example above, the pairs of 2-type β form a ladder:
  -- u_{t_j} ≺₁ u_{t_j+1} ≺₁ u_{t_i} ≺₁ u_{t_i+1}. (♣)"
  have hclub : ∀ i j, 1 ≤ i → i < j → j ≤ r →
      lt (u (t j)) (u (t j + 1)) ∧ lt (u (t j + 1)) (u (t i)) ∧ lt (u (t i)) (u (t i + 1)) :=
    fun i j hi hij hj =>
      ⟨hright j (hi.trans hij.le) hj, hleft i j hi hij hj, hright i hi (hij.le.trans hj)⟩
  -- paper: "Now fix i < r. By (♣), u_{t_{i+1}} lies to the left of u_{t_i} and u_{t_i+1} to
  -- its right, so t_i + 1 < t_{i+1}."
  have hstep : ∀ i, 1 ≤ i → i < r → t i + 1 < t (i + 1) := by
    intro i hi hir
    have hl : lt (u (t (i + 1))) (u (t i)) :=
      hlt.2.1 _ _ _ (hclub i (i + 1) hi (Nat.lt_succ_self i) hir).1
        (hclub i (i + 1) hi (Nat.lt_succ_self i) hir).2.1
    have hr' : lt (u (t i)) (u (t i + 1)) := (hclub i (i + 1) hi (Nat.lt_succ_self i) hir).2.2
    rcases Nat.lt_or_eq_of_le
      (Nat.add_one_le_iff.mpr (ht i (i + 1) hi (Nat.lt_succ_self i) hir)) with h | h
    · exact h
    · exact (hlt.1 _ (hlt.2.1 _ _ _ (h ▸ hl) hr')).elim
  -- paper: "Let s_i < t_{i+1} be the largest index such that u_{s_i} lies to the right of
  -- u_{t_i}; as t_i + 1 qualifies, s_i > t_i."
  obtain ⟨s, hs⟩ := Shrink.step3 lt u t r
    (fun i hi hir => ⟨hstep i hi hir, hright i hi hir.le⟩)
  -- the indices s_i and s_i + 1 lie in the range 1, …, n − 1
  have hrange : ∀ i, 1 ≤ i → i < r → 1 ≤ s i ∧ s i + 1 < n := fun i hi hir =>
    ⟨(hmem i hi hir.le).1.trans (hs i hi hir).1.le,
      (Nat.succ_le_of_lt (hs i hi hir).2.1).trans_lt
        (hmem (i + 1) (Nat.le_add_left 1 i) (Nat.succ_le_of_lt hir)).2.1⟩
  -- paper: "Then u_{s_i+1} lies to the left of u_{t_i}, by the choice of s_i, or by (♣) if
  -- s_i + 1 = t_{i+1}."
  have hsl : ∀ i, 1 ≤ i → i < r → lt (u (s i + 1)) (u (t i)) := by
    intro i hi hir
    rcases Nat.lt_or_eq_of_le (Nat.add_one_le_iff.mpr (hs i hi hir).2.1) with h | h
    · -- by the choice of s_i
      rcases hlt.2.2 (u (t i)) (u (s i + 1))
        (hu (t i) (s i + 1) (hmem i hi hir.le).1 (Nat.lt_succ_of_lt (hs i hi hir).1)
          (hrange i hi hir).2.le) with h' | h'
      · exact ((hs i hi hir).2.2.2 (s i + 1) (Nat.lt_succ_self _) h h').elim
      · exact h'
    · -- by (♣) if s_i + 1 = t_{i+1}
      exact h ▸ hlt.2.1 _ _ _ (hclub i (i + 1) hi (Nat.lt_succ_self i) hir).1
        (hclub i (i + 1) hi (Nat.lt_succ_self i) hir).2.1
  -- paper: "Hence u_{s_i+1} ≺₁ u_{t_i} ≺₁ u_{s_i} (♠), i.e. (u_{s_i}, u_{s_i+1}) jumps
  -- leftwards over u_{t_i}, and τ_{s_i} places y to the left of x."
  have hspade : ∀ i, 1 ≤ i → i < r → lt (u (s i + 1)) (u (t i)) ∧ lt (u (t i)) (u (s i)) :=
    fun i hi hir => ⟨hsl i hi hir, (hs i hi hir).2.2.1⟩
  have hjump : ∀ i, 1 ≤ i → i < r → lt (u (s i + 1)) (u (s i)) :=
    fun i hi hir => hlt.2.1 _ _ _ (hspade i hi hir).1 (hspade i hi hir).2
  have hsQ : ∀ i, 1 ≤ i → i < r → τ (s i) ∈ Q := fun i hi hir =>
    hQ (s i) (hrange i hi hir).1 ((Nat.lt_succ_self _).trans (hrange i hi hir).2)
      (hjump i hi hir)
  -- paper: "Moreover, τ_{s_i} ≠ τ_{s_j} for i < j < r."
  have hne : ∀ i j, 1 ≤ i → i < j → j < r → τ (s i) ≠ τ (s j) := by
    intro i j hi hij hjr
    -- paper: "Indeed, suppose otherwise."
    by_contra heq
    -- paper: "As s_i < t_{i+1} ≤ t_j < s_j and (†) fails for s_i and s_j, the element
    -- u_{s_j+1} lies to the right of u_{s_i}."
    have hss : s i < s j :=
      calc s i < t (i + 1) := (hs i hi (hij.trans hjr)).2.1
        _ ≤ t j := hmono (i + 1) j (Nat.le_add_left 1 i) (Nat.succ_le_of_lt hij) hjr.le
        _ < s j := (hs j (hi.trans hij.le) hjr).1
    have hfail' : ¬ Shrink.Dagger lt u (s i) (s j) := fun hd =>
      hno ⟨s i, s j, (hrange i hi (hij.trans hjr)).1, hss,
        (Nat.lt_succ_self _).trans (hrange j (hi.trans hij.le) hjr).2, heq, hd⟩
    have h1 : lt (u (s i)) (u (s j + 1)) := by
      rcases hlt.2.2 (u (s i)) (u (s j + 1))
        (hu (s i) (s j + 1) (hrange i hi (hij.trans hjr)).1 (Nat.lt_succ_of_lt hss)
          (hrange j (hi.trans hij.le) hjr).2.le) with h | h
      · exact h
      · exact (hfail' (Or.inl ⟨hjump i hi (hij.trans hjr), h⟩)).elim
    -- paper: "By (♠) and (♣), it then also lies to the right of u_{t_i} and of u_{t_j},
    -- which contradicts (♠) for j."
    have h2 : lt (u (t i)) (u (s j + 1)) :=
      hlt.2.1 _ _ _ (hspade i hi (hij.trans hjr)).2 h1
    have h3 : lt (u (t j)) (u (s j + 1)) :=
      hlt.2.1 _ _ _ (hlt.2.1 _ _ _ (hclub i j hi hij hjr.le).1 (hclub i j hi hij hjr.le).2.1) h2
    exact hlt.1 _ (hlt.2.1 _ _ _ h3 (hspade j (hi.trans hij.le) hjr).1)
  -- paper: "Let p and q be the numbers of 2-types in β_φ placing y to the right and to the
  -- left of x, respectively. So β is taken by at most q + 1 of the τ_s."
  have hrq : r ≤ Q.ncard + 1 := Shrink.step4 Q hQfin (fun i => τ (s i)) r hsQ hne
  exact hr ▸ hrq

/-- Paper: "As $p{+}q \leqslant \rmN_2$,"

No `2`-type of `β_φ` places `y` both to the right and to the left of `x`.

Paper uses: none -/
theorem Shrink.step5 (hfin : (twoTypes O (scott χ χs)).Finite) :
    {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard +
      {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard ≤ N₂ (scott χ χs) := by
  have hdisj : Disjoint {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}
      {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ} := by
    refine Set.disjoint_left.mpr ?_
    rintro τ ⟨⟨B, _, _, 𝔅, a, b, hord, hab, rfl⟩, hR⟩ ⟨_, hL⟩
    exact hab ((hord.1 1 Shrink.le_mem_O).antisymm a b hR.2 hL.2)
  rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1)]
  exact Set.ncard_le_ncard (Set.union_subset (fun _ h => h.1) (fun _ h => h.1)) hfin

/-- Paper: "counting the $n{-}1$ indices~$s$ by $2$-types ... $n - 1 \leqslant p(q{+}1) +
q(p{+}1)$"

Each of the `n − 1` indices takes a type of `P` or of `Q`; each type of `P` is taken at most
`|Q| + 1` times, and each type of `Q` at most `|P| + 1` times.

Paper uses: none -/
theorem Shrink.step6 {T : Type} (τ : ℕ → T) (n : ℕ) (P Q : Set T) (hP : P.Finite)
    (hQ : Q.Finite) (hτ : ∀ s, 1 ≤ s → s < n → τ s ∈ P ∨ τ s ∈ Q)
    (hR : ∀ β ∈ P, {s | 1 ≤ s ∧ s < n ∧ τ s = β}.ncard ≤ Q.ncard + 1)
    (hL : ∀ β ∈ Q, {s | 1 ≤ s ∧ s < n ∧ τ s = β}.ncard ≤ P.ncard + 1) :
    n - 1 ≤ P.ncard * (Q.ncard + 1) + Q.ncard * (P.ncard + 1) := by
  classical
  have hfinS : ∀ β, {s | 1 ≤ s ∧ s < n ∧ τ s = β}.Finite := fun β =>
    (Set.finite_lt_nat n).subset fun s hs => hs.2.1
  have hfib : ∀ (R R' : Set T), R.Finite →
      (∀ β ∈ R, {s | 1 ≤ s ∧ s < n ∧ τ s = β}.ncard ≤ R'.ncard + 1) →
      ((Finset.Ico 1 n).filter (fun s => τ s ∈ R)).card ≤ R.ncard * (R'.ncard + 1) := by
    intro R R' hR' hb
    rw [Finset.card_eq_sum_card_fiberwise (f := τ) (t := hR'.toFinset)
      (fun s hs => hR'.mem_toFinset.mpr (Finset.mem_filter.mp hs).2)]
    calc ∑ β ∈ hR'.toFinset,
          (((Finset.Ico 1 n).filter (fun s => τ s ∈ R)).filter (fun s => τ s = β)).card
        ≤ ∑ _β ∈ hR'.toFinset, (R'.ncard + 1) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          refine le_trans ?_ (hb β (hR'.mem_toFinset.mp hβ))
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (hfinS β)
          intro s hs
          have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
          have hs'' := Finset.mem_Ico.mp (Finset.mem_filter.mp hs'.1).1
          exact ⟨hs''.1, hs''.2, hs'.2⟩
      _ = R.ncard * (R'.ncard + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card R hR']
  have hcover : Finset.Ico 1 n ⊆
      (Finset.Ico 1 n).filter (fun s => τ s ∈ P) ∪ (Finset.Ico 1 n).filter (fun s => τ s ∈ Q) := by
    intro s hs
    have hs' := Finset.mem_Ico.mp hs
    rcases hτ s hs'.1 hs'.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h⟩)
  calc n - 1 = (Finset.Ico 1 n).card := (Nat.card_Ico 1 n).symm
    _ ≤ ((Finset.Ico 1 n).filter (fun s => τ s ∈ P) ∪
          (Finset.Ico 1 n).filter (fun s => τ s ∈ Q)).card := Finset.card_le_card hcover
    _ ≤ ((Finset.Ico 1 n).filter (fun s => τ s ∈ P)).card +
          ((Finset.Ico 1 n).filter (fun s => τ s ∈ Q)).card := Finset.card_union_le _ _
    _ ≤ P.ncard * (Q.ncard + 1) + Q.ncard * (P.ncard + 1) :=
        Nat.add_le_add (hfib P Q hP hR) (hfib Q P hQ hL)

/-- Paper: "$p(q{+}1) + q(p{+}1) \leqslant \tfrac{1}{2}\rmN_2^2 + \rmN_2$"

Both sides are doubled, to stay within the natural numbers.

Paper uses: none -/
theorem Shrink.step7 (p q N : ℕ) (hpq : p + q ≤ N) :
    2 * (p * (q + 1) + q * (p + 1)) ≤ N ^ 2 + 2 * N := by
  have h1 : (p + q) * (p + q) ≤ N * N := Nat.mul_le_mul hpq hpq
  have h2 : 4 * (p * q) ≤ (p + q) * (p + q) := by
    rcases Nat.le_total p q with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (d * d)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (d * d)]
  nlinarith

/-- Paper: "$\tfrac{1}{2}\rmN_2^2 + \rmN_2 < (\rmN_2{+}1)^2 - 1$"

Both sides are doubled. The inequality is strict because `N₂ ≥ 1`.

Paper uses: none -/
theorem Shrink.step8 (N : ℕ) (hN : 1 ≤ N) : N ^ 2 + 2 * N < 2 * ((N + 1) ^ 2 - 1) := by
  have h1 : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
  have h2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  omega

/-- The paragraph *Finding a cut*: if `n ≥ (N₂ + 1)²`, then some `s < t` satisfy `τ_s = τ_t`
and `(†)`.

Paper uses: none -/
theorem Shrink.finding_a_cut [Finite A] (𝔄 : Model χ χs A)
    (hfin : (twoTypes O (scott χ χs)).Finite) (n : ℕ) (u : ℕ → A)
    (hu : ∀ s t, 1 ≤ s → s < t → t ≤ n → u s ≠ u t) (hN : 1 ≤ N₂ (scott χ χs))
    (hn : (N₂ (scott χ χs) + 1) ^ 2 ≤ n) :
    ∃ s t, 1 ≤ s ∧ s < t ∧ t < n ∧ Shrink.tau 𝔄 u s = Shrink.tau 𝔄 u t ∧
      Shrink.Dagger (Shrink.Left 𝔄) u s t := by
  -- paper: "Suppose that no s < t satisfies τ_s = τ_t and (†)."
  by_contra hno
  -- not in the paper: `≺₁` is a strict linear order, and so is its reverse
  have hlin : Shrink.StrictLin (Shrink.Left 𝔄) := Shrink.strictLin_left 𝔄
  have hlin' : Shrink.StrictLin fun a b => Shrink.Left 𝔄 b a := Shrink.strictLin_reverse hlin
  -- not in the paper: every τ_s is a 2-type of β_φ, and it places y to the right (left) of x
  -- exactly when u_{s+1} lies to the right (left) of u_s
  have hτ : ∀ s, 1 ≤ s → s < n → Shrink.tau 𝔄 u s ∈ twoTypes O (scott χ χs) ∧
      (PlacesRight (Shrink.tau 𝔄 u s) ↔ Shrink.Left 𝔄 (u s) (u (s + 1))) ∧
      (PlacesLeft (Shrink.tau 𝔄 u s) ↔ Shrink.Left 𝔄 (u (s + 1)) (u s)) :=
    fun s hs hsn => Shrink.realised_type 𝔄 (u s) (u (s + 1))
      (hu s (s + 1) hs (Nat.lt_succ_self s) (Nat.succ_le_of_lt hsn))
  -- paper: "Let β be a 2-type placing y to the right of x, ... Let p and q be the numbers of
  -- 2-types in β_φ placing y to the right and to the left of x, respectively. So β is taken
  -- by at most q + 1 of the τ_s."
  have hR : ∀ β ∈ {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ},
      {s | 1 ≤ s ∧ s < n ∧ Shrink.tau 𝔄 u s = β}.ncard ≤
        {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard + 1 := by
    intro β hβ
    exact Shrink.ladder (Shrink.Left 𝔄) hlin u n hu (Shrink.tau 𝔄 u) hno β
      (fun s hs hsn h => (hτ s hs hsn).2.1.mp (h ▸ hβ.2))
      {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ} (hfin.subset fun _ h => h.1)
      (fun s hs hsn h => ⟨(hτ s hs hsn).1, (hτ s hs hsn).2.2.mpr h⟩)
  -- paper: "Symmetrically (reverse ⪯₁), every 2-type placing y to the left of x is taken at
  -- most p + 1 times."
  have hL : ∀ β ∈ {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ},
      {s | 1 ≤ s ∧ s < n ∧ Shrink.tau 𝔄 u s = β}.ncard ≤
        {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard + 1 := by
    intro β hβ
    exact Shrink.ladder (fun a b => Shrink.Left 𝔄 b a) hlin' u n hu (Shrink.tau 𝔄 u)
      (fun ⟨s, t, hs, hst, htn, he, hd⟩ => hno ⟨s, t, hs, hst, htn, he, Or.symm hd⟩) β
      (fun s hs hsn h => (hτ s hs hsn).2.2.mp (h ▸ hβ.2))
      {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ} (hfin.subset fun _ h => h.1)
      (fun s hs hsn h => ⟨(hτ s hs hsn).1, (hτ s hs hsn).2.1.mpr h⟩)
  -- paper: "As p + q ≤ N₂, counting the n − 1 indices s by 2-types contradicts
  -- n ≥ (N₂ + 1)²: n − 1 ≤ p(q + 1) + q(p + 1) ≤ ½N₂² + N₂ < (N₂ + 1)² − 1."
  have hpq : {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard +
      {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard ≤ N₂ (scott χ χs) :=
    Shrink.step5 hfin
  have hcount : n - 1 ≤
      {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard *
          ({τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard + 1) +
        {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard *
          ({τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard + 1) :=
    Shrink.step6 (Shrink.tau 𝔄 u) n _ _ (hfin.subset fun _ h => h.1)
      (hfin.subset fun _ h => h.1)
      (fun s hs hsn => ((hlin.2.2 (u s) (u (s + 1))
        (hu s (s + 1) hs (Nat.lt_succ_self s) (Nat.succ_le_of_lt hsn))).imp
          (fun h => ⟨(hτ s hs hsn).1, (hτ s hs hsn).2.1.mpr h⟩)
          (fun h => ⟨(hτ s hs hsn).1, (hτ s hs hsn).2.2.mpr h⟩)))
      hR hL
  have hchain : 2 * (n - 1) < 2 * ((N₂ (scott χ χs) + 1) ^ 2 - 1) :=
    calc 2 * (n - 1) ≤ 2 *
          ({τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard *
              ({τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard + 1) +
            {τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesLeft τ}.ncard *
              ({τ | τ ∈ twoTypes O (scott χ χs) ∧ PlacesRight τ}.ncard + 1)) :=
          Nat.mul_le_mul_left 2 hcount
      _ ≤ N₂ (scott χ χs) ^ 2 + 2 * N₂ (scott χ χs) := Shrink.step7 _ _ _ hpq
      -- not in the paper: the last inequality is strict because N₂ ≥ 1
      _ < 2 * ((N₂ (scott χ χs) + 1) ^ 2 - 1) := Shrink.step8 _ hN
  exact absurd (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hn 1)) (not_le.mpr hchain)

/-! ## Performing the cut, and nothing breaks -/

/-- The distinguished relations of `ℭ`, unfolded. -/
theorem Shrink.cut_ord (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂) (o : OrdSym)
    (a b : Shrink.Kept 𝔄 a₂ c₂) :
    (Shrink.cut 𝔄 a₁ a₂ c₂ h).ord o a b ↔
      𝔄.str.ord o a.1 b.1 ∨ (o = OrdSym.succ 2 ∧ a.1 = a₁ ∧ b.1 = c₂) := Iff.rfl

open Classical in
/-- The predicates of `ℭ`, unfolded. -/
theorem Shrink.cut_rel (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂) (P : ν)
    (l : List (Shrink.Kept 𝔄 a₂ c₂)) :
    (Shrink.cut 𝔄 a₁ a₂ c₂ h).rel P l ↔
      if l.map Subtype.val = [a₁, c₂] then 𝔄.str.rel P [a₁, a₂]
      else if l.map Subtype.val = [c₂, a₁] then 𝔄.str.rel P [a₂, a₁]
      else 𝔄.str.rel P (l.map Subtype.val) := Iff.rfl

open Classical in
/-- The predicates of `ℭ` on pairs, unfolded. -/
theorem Shrink.cut_rel_pair (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂) (P : ν)
    (a b : Shrink.Kept 𝔄 a₂ c₂) :
    (Shrink.cut 𝔄 a₁ a₂ c₂ h).rel P [a, b] ↔
      if [a.1, b.1] = [a₁, c₂] then 𝔄.str.rel P [a₁, a₂]
      else if [a.1, b.1] = [c₂, a₁] then 𝔄.str.rel P [a₂, a₁]
      else 𝔄.str.rel P [a.1, b.1] := Iff.rfl

/-- A list whose image is a list of two elements has two elements. -/
theorem Shrink.map_eq_pair {α β : Type} (f : α → β) (l : List α) (x y : β)
    (h : l.map f = [x, y]) : ∃ s t, l = [s, t] ∧ f s = x ∧ f t = y := by
  match l, h with
  | [], h => simp at h
  | [_], h => simp at h
  | [s, t], h => exact ⟨s, t, rfl, by simpa using h⟩
  | _ :: _ :: _ :: _, h => simp at h

/-- Under an assignment none of whose pairs of values is `(a₁, c₂)`, an atom without constants
holds in `ℭ` exactly when it holds in `𝔄`. -/
theorem Shrink.cut_holds (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂)
    (g : Var → Shrink.Kept 𝔄 a₂ c₂) (hg : ∀ v w, ¬ ((g v).1 = a₁ ∧ (g w).1 = c₂))
    (α : Atom ν κ) (hα : ∀ t ∈ α.terms, ∃ v, t = Term.var v) :
    (Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom g α ↔ 𝔄.str.HoldsAtom (fun v => (g v).1) α := by
  cases α with
  | eq s t =>
    obtain ⟨v, rfl⟩ := hα s (by simp [Atom.terms])
    obtain ⟨w, rfl⟩ := hα t (by simp [Atom.terms])
    exact Subtype.ext_iff
  | ord o s t =>
    obtain ⟨v, rfl⟩ := hα s (by simp [Atom.terms])
    obtain ⟨w, rfl⟩ := hα t (by simp [Atom.terms])
    exact ⟨fun h' => h'.resolve_right fun h'' => hg v w h''.2, Or.inl⟩
  | rel P ts =>
    have hmap : (ts.map ((Shrink.cut 𝔄 a₁ a₂ c₂ h).val g)).map Subtype.val =
        ts.map (𝔄.str.val fun v => (g v).1) := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      obtain ⟨v, rfl⟩ := hα t ht
      rfl
    have hval : ∀ t ∈ ts, ∃ v, 𝔄.str.val (fun v => (g v).1) t = (g v).1 := by
      intro t ht
      obtain ⟨v, rfl⟩ := hα t ht
      exact ⟨v, rfl⟩
    show (Shrink.cut 𝔄 a₁ a₂ c₂ h).rel P (ts.map ((Shrink.cut 𝔄 a₁ a₂ c₂ h).val g)) ↔
      𝔄.str.rel P (ts.map (𝔄.str.val fun v => (g v).1))
    rw [Shrink.cut_rel, hmap, if_neg, if_neg]
    · intro heq
      obtain ⟨s, t, rfl, hs, ht⟩ := Shrink.map_eq_pair _ _ _ _ heq
      obtain ⟨v, hv⟩ := hval s (by simp)
      obtain ⟨w, hw⟩ := hval t (by simp)
      exact hg w v ⟨hw.symm.trans ht, hv.symm.trans hs⟩
    · intro heq
      obtain ⟨s, t, rfl, hs, ht⟩ := Shrink.map_eq_pair _ _ _ _ heq
      obtain ⟨v, hv⟩ := hval s (by simp)
      obtain ⟨w, hw⟩ := hval t (by simp)
      exact hg v w ⟨hv.symm.trans hs, hw.symm.trans ht⟩

/-- An atom all of whose terms are the variable `v` has its variables in `{v}`. -/
theorem Shrink.vars_subset (α : Atom ν κ) (v : Var) (h : ∀ t ∈ α.terms, t = Term.var v) :
    α.vars ⊆ {v} := by
  rintro u ⟨t, ht, hu⟩
  rw [h t ht] at hu
  exact hu

/-- Not in the paper: `a₁ ≺₂ a₂ ⪯₂ c₁ ≺₂ c₂`, so `a₂ ≺₂ c₂` and `a₁ ≺₂ c₂`.

Paper uses: none -/
theorem Shrink.below (𝔄 : Model χ χs A) (a₁ a₂ c₁ c₂ : A) (h₁ : succOf 𝔄.le₂ a₁ a₂)
    (h₂ : succOf 𝔄.le₂ c₁ c₂) (h₁₂ : 𝔄.le₂ a₂ c₁) :
    strict 𝔄.le₂ a₂ c₂ ∧ strict 𝔄.le₂ a₁ c₂ := by
  let _i : LinearOrder A := Shrink.linOrd 𝔄.le₂_linear
  have h1 : a₁ < a₂ := h₁.1
  have h2 : c₁ < c₂ := h₂.1
  have h3 : a₂ ≤ c₁ := h₁₂
  exact ⟨(by order : a₂ < c₂), (by order : a₁ < c₂)⟩

/-- Not in the paper: "inheriting all else from `𝔄`" for `2`-types. In `ℭ`, every pair other
than `(a₁, c₂)` and `(c₂, a₁)` has the `2`-type that it has in `𝔄`. In the paper this holds by
the definition of `ℭ`; here `ℭ` is given by its relations.

Paper uses: none -/
theorem Shrink.cut_inherits (hφ : IsNormalForm O χ χs) (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A)
    (h : strict 𝔄.le₂ a₁ a₂) (hne : a₁ ≠ c₂) (a b : Shrink.Kept 𝔄 a₂ c₂)
    (hab : ¬ (a.1 = a₁ ∧ b.1 = c₂)) (hba : ¬ (a.1 = c₂ ∧ b.1 = a₁)) :
    tp2 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h) a b = tp2 O (scott χ χs) 𝔄.str a.1 b.1 := by
  have key : ∀ α ∈ sigAtoms O (scott χ χs) Set.univ,
      ((Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg a b) α ↔ 𝔄.str.HoldsAtom (asg a.1 b.1) α) := by
    intro α hα
    have hg : ∀ v w, ¬ ((asg a b v).1 = a₁ ∧ (asg a b w).1 = c₂) := by
      intro v w hh
      cases v <;> cases w
      · exact hne (hh.1.symm.trans hh.2)
      · exact hab hh
      · exact hba ⟨hh.2, hh.1⟩
      · exact hne (hh.1.symm.trans hh.2)
    have hfun : (fun v => (asg a b v).1) = asg a.1 b.1 := by
      funext v
      cases v <;> rfl
    rw [Shrink.cut_holds 𝔄 a₁ a₂ c₂ h (asg a b) hg α
      (Shrink.terms_var _ (Shrink.consts_empty hφ) _ α hα), hfun]
  ext α
  exact ⟨fun hh => ⟨hh.1, (key α hh.1).mp hh.2⟩, fun hh => ⟨hh.1, (key α hh.1).mpr hh.2⟩⟩

/-- Not in the paper: "inheriting all else from `𝔄`" for `1`-types. In `ℭ`, every element has
the `1`-type that it has in `𝔄`.

Paper uses: none -/
theorem Shrink.cut_inherits_one (hφ : IsNormalForm O χ χs) (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A)
    (h : strict 𝔄.le₂ a₁ a₂) (hne : a₁ ≠ c₂) (a : Shrink.Kept 𝔄 a₂ c₂) :
    tp1 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h) a = tp1 O (scott χ χs) 𝔄.str a.1 := by
  have key : ∀ α ∈ sigAtoms O (scott χ χs) {Var.x},
      ((Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg a a) α ↔ 𝔄.str.HoldsAtom (asg a.1 a.1) α) := by
    intro α hα
    have hg : ∀ v w, ¬ ((asg a a v).1 = a₁ ∧ (asg a a w).1 = c₂) := by
      intro v w hh
      cases v <;> cases w <;> exact hne (hh.1.symm.trans hh.2)
    have hfun : (fun v => (asg a a v).1) = asg a.1 a.1 := by
      funext v
      cases v <;> rfl
    rw [Shrink.cut_holds 𝔄 a₁ a₂ c₂ h (asg a a) hg α
      (Shrink.terms_var _ (Shrink.consts_empty hφ) _ α hα), hfun]
  ext α
  exact ⟨fun hh => ⟨hh.1, (key α hh.1).mp hh.2⟩, fun hh => ⟨hh.1, (key α hh.1).mpr hh.2⟩⟩

/-- Not in the paper: by the definition of `ℭ`, `S₂` relates `a₁` to `c₂` there, so `a₁` and
`c₂` are close in `ℭ`, in either order.

Paper uses: none -/
theorem Shrink.cut_close (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂)
    (hne : a₁ ≠ c₂) (hk₁ : ¬ (𝔄.le₂ a₂ a₁ ∧ strict 𝔄.le₂ a₁ c₂))
    (hk₂ : ¬ (𝔄.le₂ a₂ c₂ ∧ strict 𝔄.le₂ c₂ c₂)) :
    Close O (Shrink.cut 𝔄 a₁ a₂ c₂ h) ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩ ∧
      Close O (Shrink.cut 𝔄 a₁ a₂ c₂ h) ⟨c₂, hk₂⟩ ⟨a₁, hk₁⟩ := by
  exact ⟨⟨fun e => hne (congrArg Subtype.val e), 2, Shrink.succ_mem_O,
      Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩,
    ⟨fun e => hne (congrArg Subtype.val e).symm, 2, Shrink.succ_mem_O,
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩

/-- Not in the paper: two surviving elements that are close in `𝔄` are close in `ℭ`, and they
are not the pair `a₁, c₂`, which is remote in `𝔄` as `a₂` lies between.

Paper uses: none -/
theorem Shrink.close_kept (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂)
    (h' : strict 𝔄.le₂ a₂ c₂) (a w : Shrink.Kept 𝔄 a₂ c₂) (hcl : Close O 𝔄.str a.1 w.1) :
    Close O (Shrink.cut 𝔄 a₁ a₂ c₂ h) a w ∧ ¬ (a.1 = a₁ ∧ w.1 = c₂) ∧
      ¬ (a.1 = c₂ ∧ w.1 = a₁) := by
  obtain ⟨hne', i, hi, hS⟩ := hcl
  have hi2 : i = 2 := (Shrink.succ_mem_O_iff i).mp hi
  subst hi2
  refine ⟨⟨fun e => hne' (congrArg Subtype.val e), 2, hi, hS.imp Or.inl Or.inl⟩, ?_, ?_⟩
  · rintro ⟨e1, e2⟩
    rw [𝔄.le₂_succ, e1, e2] at hS
    rcases hS with hS | hS
    · exact hS.2 ⟨a₂, h, h'⟩
    · exact hS.1.2 (𝔄.le₂_linear.trans _ _ _ h.1 h'.1)
  · rintro ⟨e1, e2⟩
    rw [𝔄.le₂_succ, e1, e2] at hS
    rcases hS with hS | hS
    · exact hS.1.2 (𝔄.le₂_linear.trans _ _ _ h.1 h'.1)
    · exact hS.2 ⟨a₂, h, h'⟩

/-- Not in the paper: the cut deletes `a₂`, so `ℭ` has fewer elements than `𝔄`. This is why
the repetition of cuts ends.

Paper uses: none -/
theorem Shrink.card_kept_lt [Finite A] (𝔄 : Model χ χs A) (a₂ c₂ : A)
    (h : strict 𝔄.le₂ a₂ c₂) : Nat.card (Shrink.Kept 𝔄 a₂ c₂) < Nat.card A := by
  exact Finite.card_subtype_lt (x := a₂) fun hp => hp ⟨𝔄.le₂_linear.refl a₂, h⟩

/-- Paper: "Now $\elc_2$ sits directly above~$\ela_1$, and no other pair changes its
closeness."

Among the surviving elements, `b` sits directly above `a` exactly when it does so in `𝔄`, or
`a = a₁` and `b = c₂`.

Paper uses: none -/
theorem Shrink.step9 (𝔄 : Model χ χs A) (a₁ a₂ c₁ c₂ : A) (h₁ : succOf 𝔄.le₂ a₁ a₂)
    (h₂ : succOf 𝔄.le₂ c₁ c₂) (h₁₂ : 𝔄.le₂ a₂ c₁) (a b : Shrink.Kept 𝔄 a₂ c₂) :
    succOf (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) a b ↔
      succOf 𝔄.le₂ a.1 b.1 ∨ (a.1 = a₁ ∧ b.1 = c₂) := by
  let _i : LinearOrder A := Shrink.linOrd 𝔄.le₂_linear
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have h₁a : a₁ < a₂ := h₁.1
  have h₁b : ∀ c, ¬ (a₁ < c ∧ c < a₂) := fun c hc => h₁.2 ⟨c, hc⟩
  have h₂a : c₁ < c₂ := h₂.1
  have h₁₂' : a₂ ≤ c₁ := h₁₂
  have ha' : ¬ (a₂ ≤ a ∧ a < c₂) := ha
  have hb' : ¬ (a₂ ≤ b ∧ b < c₂) := hb
  show (a < b ∧ ¬ ∃ c : Shrink.Kept 𝔄 a₂ c₂, a < c.1 ∧ c.1 < b) ↔
    ((a < b ∧ ¬ ∃ c, a < c ∧ c < b) ∨ (a = a₁ ∧ b = c₂))
  constructor
  · rintro ⟨hab, hno⟩
    by_cases hex : ∃ c, a < c ∧ c < b
    · right
      obtain ⟨c, hac, hcb⟩ := hex
      have hc : a₂ ≤ c ∧ c < c₂ := by
        by_contra hc
        exact hno ⟨⟨c, hc⟩, hac, hcb⟩
      have _hc1 := hc.1
      have _hc2 := hc.2
      have ha₂ : a < a₂ := by
        by_contra hcon
        exact ha' ⟨not_lt.mp hcon, by order⟩
      have hale : a ≤ a₁ := by
        by_contra hcon
        exact h₁b a ⟨not_le.mp hcon, ha₂⟩
      have hb₂ : c₂ ≤ b := by
        by_contra hcon
        exact hb' ⟨by order, not_le.mp hcon⟩
      constructor
      · by_contra hne
        exact hno ⟨⟨a₁, fun hh => absurd hh.1 (not_le.mpr h₁a)⟩,
          lt_of_le_of_ne hale hne, by order⟩
      · by_contra hne
        exact hno ⟨⟨c₂, fun hh => hh.2.2 hh.2.1⟩, by order,
          lt_of_le_of_ne hb₂ (Ne.symm hne)⟩
    · exact Or.inl ⟨hab, hex⟩
  · rintro (⟨hab, hno⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hab, fun ⟨c, hc⟩ => hno ⟨c.1, hc⟩⟩
    · refine ⟨by order, ?_⟩
      rintro ⟨⟨c, hc⟩, hac, hcb⟩
      have hac' : a < c := hac
      have hcb' : c < b := hcb
      have hc' : ¬ (a₂ ≤ c ∧ c < b) := hc
      have : a₂ ≤ c := by
        by_contra hcon
        exact h₁b c ⟨hac', not_le.mp hcon⟩
      exact hc' ⟨this, hcb'⟩

/-- Paper: "The type~$\tau_s$ contains $\pS_2(\varx,\vary)$, as $\elu_{s+1}$ sits
directly above~$\elu_s$."

Paper uses: none -/
theorem Shrink.step10 (𝔄 : Model χ χs A) (a₁ a₂ : A) (h₁ : succOf 𝔄.le₂ a₁ a₂) :
    (Atom.ord (OrdSym.succ 2) Term.x Term.y : Atom ν κ) ∈
      tp2 O (scott χ χs) 𝔄.str a₁ a₂ := by
  refine ⟨Shrink.ord_mem_sigAtoms _ _ Shrink.succ_mem_O _ _ _ (Set.mem_univ _)
    (Set.mem_univ _), ?_⟩
  show 𝔄.str.ord (OrdSym.succ 2) a₁ a₂
  rw [𝔄.le₂_succ]
  exact h₁

/-- Paper: "It agrees with the $1$-types of $\ela_1$ and~$\elc_2$, as $\tau_s = \tau_t$."

The atoms in `x` alone belong to `τ_s` exactly when they hold of `a₁`, and the atoms in `y`
alone belong to `τ_s` exactly when they hold of `c₂`.

Paper uses: none -/
theorem Shrink.step11 (𝔄 : Model χ χs A) (a₁ a₂ c₁ c₂ : A)
    (hτ : tp2 O (scott χ χs) 𝔄.str a₁ a₂ = tp2 O (scott χ χs) 𝔄.str c₁ c₂) :
    (∀ α ∈ sigAtoms O (scott χ χs) {Var.x},
        α ∈ tp2 O (scott χ χs) 𝔄.str a₁ a₂ ↔ 𝔄.str.HoldsAtom (asg a₁ a₁) α) ∧
      ∀ α ∈ sigAtoms O (scott χ χs) {Var.y},
        α ∈ tp2 O (scott χ χs) 𝔄.str a₁ a₂ ↔ 𝔄.str.HoldsAtom (asg c₂ c₂) α := by
  constructor
  · intro α hα
    have hsig : α ∈ sigAtoms O (scott χ χs) Set.univ := ⟨hα.1, hα.2.1, Set.subset_univ _⟩
    have hiff : 𝔄.str.HoldsAtom (asg a₁ a₂) α ↔ 𝔄.str.HoldsAtom (asg a₁ a₁) α :=
      Shrink.holdsAtom_congr _ _ _ α fun v hv => by
        rw [Set.mem_singleton_iff.mp (hα.2.2 hv)]
        rfl
    exact ⟨fun hh => hiff.mp hh.2, fun hh => ⟨hsig, hiff.mpr hh⟩⟩
  · intro α hα
    have hsig : α ∈ sigAtoms O (scott χ χs) Set.univ := ⟨hα.1, hα.2.1, Set.subset_univ _⟩
    have hiff : 𝔄.str.HoldsAtom (asg c₁ c₂) α ↔ 𝔄.str.HoldsAtom (asg c₂ c₂) α :=
      Shrink.holdsAtom_congr _ _ _ α fun v hv => by
        rw [Set.mem_singleton_iff.mp (hα.2.2 hv)]
        rfl
    rw [hτ]
    exact ⟨fun hh => hiff.mp hh.2, fun hh => ⟨hsig, hiff.mpr hh⟩⟩

/-- Paper: "It places $\vary$ to the right of~$\varx$ exactly when $\ela_2$ lies to the
right of~$\ela_1$, \ie by~$(\dagger)$, exactly when $\elc_2$ does."

Paper uses: none -/
theorem Shrink.step12 [Finite A] (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (hne : a₁ ≠ a₂)
    (hdag : (Shrink.Left 𝔄 a₂ a₁ ∧ Shrink.Left 𝔄 c₂ a₁) ∨
      (Shrink.Left 𝔄 a₁ a₂ ∧ Shrink.Left 𝔄 a₁ c₂)) :
    (PlacesRight (tp2 O (scott χ χs) 𝔄.str a₁ a₂) ↔ Shrink.Left 𝔄 a₁ a₂) ∧
      (Shrink.Left 𝔄 a₁ a₂ ↔ Shrink.Left 𝔄 a₁ c₂) := by
  have hlin : Shrink.StrictLin (Shrink.Left 𝔄) := Shrink.strictLin_left 𝔄
  refine ⟨(Shrink.realised_type 𝔄 a₁ a₂ hne).2.1, ?_, ?_⟩
  · intro hl
    rcases hdag with ⟨h', _⟩ | ⟨_, h'⟩
    · exact absurd (hlin.2.1 _ _ _ hl h') (hlin.1 _)
    · exact h'
  · intro hl
    rcases hdag with ⟨_, h'⟩ | ⟨h', _⟩
    · exact absurd (hlin.2.1 _ _ _ hl h') (hlin.1 _)
    · exact h'

/-- Not in the paper: "setting `tp^ℭ(a₁, c₂) := τ_s`". In the paper the pair `(a₁, c₂)` has the
`2`-type `τ_s` in `ℭ` by definition. Here `ℭ` is given by its relations, with `⪯₁` inherited
and `S₂` relating `a₁` to `c₂`, and the equality follows from the three facts that the paper
states about `τ_s`: it contains `S₂(x, y)`, it agrees with the `1`-types of `a₁` and `c₂`, and
it places `y` on the side of `x` on which `c₂` lies of `a₁`.

Paper uses: none -/
theorem Shrink.cut_realises (hφ : IsNormalForm O χ χs) (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A)
    (h : strict 𝔄.le₂ a₁ a₂) (hc : strict 𝔄.le₂ a₁ c₂)
    (hk₁ : ¬ (𝔄.le₂ a₂ a₁ ∧ strict 𝔄.le₂ a₁ c₂))
    (hk₂ : ¬ (𝔄.le₂ a₂ c₂ ∧ strict 𝔄.le₂ c₂ c₂))
    (hS : (Atom.ord (OrdSym.succ 2) Term.x Term.y : Atom ν κ) ∈
      tp2 O (scott χ χs) 𝔄.str a₁ a₂)
    (h1 : (∀ α ∈ sigAtoms O (scott χ χs) {Var.x},
        α ∈ tp2 O (scott χ χs) 𝔄.str a₁ a₂ ↔ 𝔄.str.HoldsAtom (asg a₁ a₁) α) ∧
      ∀ α ∈ sigAtoms O (scott χ χs) {Var.y},
        α ∈ tp2 O (scott χ χs) 𝔄.str a₁ a₂ ↔ 𝔄.str.HoldsAtom (asg c₂ c₂) α)
    (hside : (PlacesRight (tp2 O (scott χ χs) 𝔄.str a₁ a₂) ↔ Shrink.Left 𝔄 a₁ a₂) ∧
      (Shrink.Left 𝔄 a₁ a₂ ↔ Shrink.Left 𝔄 a₁ c₂)) :
    tp2 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h) ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩ =
      tp2 O (scott χ χs) 𝔄.str a₁ a₂ := by
  have hlin : IsLinOrd (𝔄.str.ord (OrdSym.le 1)) := Shrink.le₁_linear 𝔄
  have hne₁₂ : a₁ ≠ a₂ := fun e => h.2 (e ▸ 𝔄.le₂_linear.refl a₁)
  have hne : a₁ ≠ c₂ := fun e => hc.2 (e ▸ 𝔄.le₂_linear.refl a₁)
  have hconst : ∀ (e : Shrink.Kept 𝔄 a₂ c₂) (α : Atom ν κ),
      (∀ t ∈ α.terms, ∃ v, t = Term.var v) →
      ((Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (fun _ => e) α ↔
        𝔄.str.HoldsAtom (fun _ => e.1) α) :=
    fun e α ht => Shrink.cut_holds 𝔄 a₁ a₂ c₂ h (fun _ => e)
      (fun _ _ hh => hne (hh.1.symm.trans hh.2)) α ht
  -- atoms in `x` alone
  have hx : ∀ α ∈ sigAtoms O (scott χ χs) {Var.x},
      ((Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩) α ↔
        𝔄.str.HoldsAtom (asg a₁ a₂) α) := by
    intro α hα
    have hsig : α ∈ sigAtoms O (scott χ χs) Set.univ := ⟨hα.1, hα.2.1, Set.subset_univ _⟩
    have e1 : (Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩) α ↔
        (Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (fun _ => ⟨a₁, hk₁⟩) α :=
      Shrink.holdsAtom_congr _ _ _ α fun v hv => by
        rw [Set.mem_singleton_iff.mp (hα.2.2 hv)]
        rfl
    have e2 := hconst ⟨a₁, hk₁⟩ α (Shrink.terms_var _ (Shrink.consts_empty hφ) _ α hα)
    have e3 : 𝔄.str.HoldsAtom (fun _ => a₁) α ↔ 𝔄.str.HoldsAtom (asg a₁ a₁) α :=
      Shrink.holdsAtom_congr _ _ _ α fun v _ => by cases v <;> rfl
    have e4 := h1.1 α hα
    exact e1.trans (e2.trans (e3.trans (e4.symm.trans
      ⟨fun hh => hh.2, fun hh => ⟨hsig, hh⟩⟩)))
  -- atoms in `y` alone
  have hy : ∀ α ∈ sigAtoms O (scott χ χs) {Var.y},
      ((Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩) α ↔
        𝔄.str.HoldsAtom (asg a₁ a₂) α) := by
    intro α hα
    have hsig : α ∈ sigAtoms O (scott χ χs) Set.univ := ⟨hα.1, hα.2.1, Set.subset_univ _⟩
    have e1 : (Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩) α ↔
        (Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (fun _ => ⟨c₂, hk₂⟩) α :=
      Shrink.holdsAtom_congr _ _ _ α fun v hv => by
        rw [Set.mem_singleton_iff.mp (hα.2.2 hv)]
        rfl
    have e2 := hconst ⟨c₂, hk₂⟩ α (Shrink.terms_var _ (Shrink.consts_empty hφ) _ α hα)
    have e3 : 𝔄.str.HoldsAtom (fun _ => c₂) α ↔ 𝔄.str.HoldsAtom (asg c₂ c₂) α :=
      Shrink.holdsAtom_congr _ _ _ α fun v _ => by cases v <;> rfl
    have e4 := h1.2 α hα
    exact e1.trans (e2.trans (e3.trans (e4.symm.trans
      ⟨fun hh => hh.2, fun hh => ⟨hsig, hh⟩⟩)))
  have key : ∀ α ∈ sigAtoms O (scott χ χs) Set.univ,
      ((Shrink.cut 𝔄 a₁ a₂ c₂ h).HoldsAtom (asg ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩) α ↔
        𝔄.str.HoldsAtom (asg a₁ a₂) α) := by
    intro α hα
    have hterms := Shrink.terms_var _ (Shrink.consts_empty hφ) _ α hα
    cases α with
    | eq s t =>
      obtain ⟨v, rfl⟩ := hterms s (by simp [Atom.terms])
      obtain ⟨w, rfl⟩ := hterms t (by simp [Atom.terms])
      cases v <;> cases w
      · exact hx _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
      · show (⟨a₁, hk₁⟩ : Shrink.Kept 𝔄 a₂ c₂) = ⟨c₂, hk₂⟩ ↔ a₁ = a₂
        exact ⟨fun e => (hne (congrArg Subtype.val e)).elim, fun e => (hne₁₂ e).elim⟩
      · show (⟨c₂, hk₂⟩ : Shrink.Kept 𝔄 a₂ c₂) = ⟨a₁, hk₁⟩ ↔ a₂ = a₁
        exact ⟨fun e => (hne (congrArg Subtype.val e).symm).elim, fun e => (hne₁₂ e.symm).elim⟩
      · exact hy _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
    | ord o s t =>
      obtain ⟨v, rfl⟩ := hterms s (by simp [Atom.terms])
      obtain ⟨w, rfl⟩ := hterms t (by simp [Atom.terms])
      have ho : o = OrdSym.le 1 ∨ o = OrdSym.succ 2 := hα.1
      cases v <;> cases w
      · exact hx _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
      · show (𝔄.str.ord o a₁ c₂ ∨ (o = OrdSym.succ 2 ∧ a₁ = a₁ ∧ c₂ = c₂)) ↔ 𝔄.str.ord o a₁ a₂
        rcases ho with rfl | rfl
        · rw [or_iff_left fun hh => OrdSym.noConfusion hh.1]
          constructor
          · intro hle
            exact (hside.2.mpr ⟨hle, fun hba => hne (hlin.antisymm _ _ hle hba)⟩).1
          · intro hle
            exact (hside.2.mp ⟨hle, fun hba => hne₁₂ (hlin.antisymm _ _ hle hba)⟩).1
        · exact ⟨fun _ => hS.2, fun _ => Or.inr ⟨rfl, rfl, rfl⟩⟩
      · show (𝔄.str.ord o c₂ a₁ ∨ (o = OrdSym.succ 2 ∧ c₂ = a₁ ∧ a₁ = c₂)) ↔ 𝔄.str.ord o a₂ a₁
        rcases ho with rfl | rfl
        · rw [or_iff_left fun hh => OrdSym.noConfusion hh.1]
          constructor
          · intro hle
            have hn : ¬ Shrink.Left 𝔄 a₁ a₂ := fun hl => (hside.2.mp hl).2 hle
            rcases hlin.total a₁ a₂ with h' | h'
            · by_contra hcon
              exact hn ⟨h', hcon⟩
            · exact h'
          · intro hle
            have hn : ¬ Shrink.Left 𝔄 a₁ c₂ := fun hl => (hside.2.mpr hl).2 hle
            rcases hlin.total a₁ c₂ with h' | h'
            · by_contra hcon
              exact hn ⟨h', hcon⟩
            · exact h'
        · rw [𝔄.le₂_succ]
          constructor
          · rintro (hs | ⟨_, e, _⟩)
            · exact (hc.2 hs.1.1).elim
            · exact (hne e.symm).elim
          · intro hs
            exact (h.2 hs.1.1).elim
      · exact hy _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
    | rel P ts =>
      have hP : (P, ts.length) ∈ (scott χ χs).preds := hα.1
      have hlen : ts.length = 1 ∨ ts.length = 2 := hφ.2.2.2.2 _ hP
      match ts, hα, hterms, hlen with
      | [], _, _, hlen => simp at hlen
      | [s], hα, hterms, _ =>
        obtain ⟨v, rfl⟩ := hterms s (by simp [Atom.terms])
        cases v
        · exact hx _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
        · exact hy _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
      | [s, t], hα, hterms, _ =>
        obtain ⟨v, rfl⟩ := hterms s (by simp [Atom.terms])
        obtain ⟨w, rfl⟩ := hterms t (by simp [Atom.terms])
        cases v <;> cases w
        · exact hx _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
        · show (Shrink.cut 𝔄 a₁ a₂ c₂ h).rel P [⟨a₁, hk₁⟩, ⟨c₂, hk₂⟩] ↔ 𝔄.str.rel P [a₁, a₂]
          rw [Shrink.cut_rel_pair, if_pos rfl]
        · show (Shrink.cut 𝔄 a₁ a₂ c₂ h).rel P [⟨c₂, hk₂⟩, ⟨a₁, hk₁⟩] ↔ 𝔄.str.rel P [a₂, a₁]
          rw [Shrink.cut_rel_pair, if_neg, if_pos rfl]
          intro e
          exact hne (List.cons.inj e).1.symm
        · exact hy _ ⟨hα.1, hα.2.1, Shrink.vars_subset _ _ (by simp [Atom.terms])⟩
      | _ :: _ :: _ :: _, _, _, hlen => simp at hlen
  ext α
  exact ⟨fun hh => ⟨hh.1, (key α hh.1).mp hh.2⟩, fun hh => ⟨hh.1, (key α hh.1).mpr hh.2⟩⟩

/-- Paper: "So $\strC$ is~ordered."

The order `⪯₁` of `ℭ` is that of `𝔄` on the surviving elements, and `S₂` of `ℭ` is the
successor relation of `⪯₂` on the surviving elements, a linear order.
Here `ℭ` inherits `⪯₁` and has `S₂(a₁, c₂)` by its definition, so this needs only the sentence
on closeness (`Shrink.step9`); the facts on `τ_s` of the three preceding sentences give
`Shrink.cut_realises`.

Paper uses: none -/
theorem Shrink.step13 (𝔄 : Model χ χs A) (a₁ a₂ c₂ : A) (h : strict 𝔄.le₂ a₁ a₂)
    (hsucc : ∀ a b : Shrink.Kept 𝔄 a₂ c₂,
      succOf (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) a b ↔
        succOf 𝔄.le₂ a.1 b.1 ∨ (a.1 = a₁ ∧ b.1 = c₂)) :
    Ordered O (Shrink.cut 𝔄 a₁ a₂ c₂ h) ∧
      IsLinOrd (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) ∧
      (Shrink.cut 𝔄 a₁ a₂ c₂ h).ord (OrdSym.succ 2) =
        succOf (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) := by
  have hlin₁ : IsLinOrd (𝔄.str.ord (OrdSym.le 1)) := Shrink.le₁_linear 𝔄
  have hlin₂ : IsLinOrd (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) :=
    ⟨fun a => 𝔄.le₂_linear.refl _,
      fun a b hab hba => Subtype.ext (𝔄.le₂_linear.antisymm _ _ hab hba),
      fun a b c => 𝔄.le₂_linear.trans _ _ _, fun a b => 𝔄.le₂_linear.total _ _⟩
  have hS : (Shrink.cut 𝔄 a₁ a₂ c₂ h).ord (OrdSym.succ 2) =
      succOf (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) := by
    funext a b
    apply propext
    rw [hsucc a b, Shrink.cut_ord, 𝔄.le₂_succ]
    exact or_congr Iff.rfl (and_iff_right rfl)
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hlin₂, hS⟩
  · have hi1 : i = 1 := (Shrink.le_mem_O_iff i).mp hi
    subst hi1
    have hle : (Shrink.cut 𝔄 a₁ a₂ c₂ h).ord (OrdSym.le 1) =
        fun a b => 𝔄.str.ord (OrdSym.le 1) a.1 b.1 := by
      funext a b
      apply propext
      rw [Shrink.cut_ord]
      exact or_iff_left fun hh => OrdSym.noConfusion hh.1
    rw [hle]
    exact ⟨fun a => hlin₁.refl _, fun a b hab hba => Subtype.ext (hlin₁.antisymm _ _ hab hba),
      fun a b c => hlin₁.trans _ _ _, fun a b => hlin₁.total _ _⟩
  · have hi2 : i = 2 := (Shrink.succ_mem_O_iff i).mp hi
    subst hi2
    exact ⟨_, hlin₂, hS, fun hh => absurd ((Shrink.le_mem_O_iff 2).mp hh) (by decide)⟩

/-- Paper: "Every $1$-type and every $2$-type realised in~$\strC$ is realised in~$\strA$, and
thus entails~$\chi$."

The types realised in `𝔄` entail `χ` by condition (ii) of the three conditions for
`𝔄 ⊨ φ`.
The sentence cites no result; `Paper uses` is a reading: "thus entails `χ`" rests on the
observation that a model of a sentence in Scott normal form satisfies the three conditions.

Paper uses: Lax238815.ThreeConditions.three_conditions -/
theorem Shrink.step14 [Finite A] [Nonempty A] (hφ : IsNormalForm O χ χs) (𝔄 : Model χ χs A)
    {C : Type} (ℭ : Struct ν κ C)
    (h1 : ∀ a : C, ∃ a' : A, tp1 O (scott χ χs) ℭ a = tp1 O (scott χ χs) 𝔄.str a')
    (h2 : ∀ a b : C, a ≠ b → ∃ a' b' : A, a' ≠ b' ∧
      tp2 O (scott χ χs) ℭ a b = tp2 O (scott χ χs) 𝔄.str a' b') :
    TypesEntail ℭ χ := by
  have h𝔄 : TypesEntail 𝔄.str χ :=
    ((Lax238815.ThreeConditions.three_conditions O χ χs hφ 𝔄.str).mp
      ⟨𝔄.ordered, 𝔄.models⟩).2.1
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨a', ha'⟩ := h1 a
    exact (Shrink.type_decides_one hφ ℭ 𝔄.str a a' ha').mpr (h𝔄.1 a')
  · obtain ⟨a', b', hne, htp⟩ := h2 a b hab
    exact (Shrink.type_decides hφ ℭ 𝔄.str a b a' b' htp).1.mpr (h𝔄.2 a' b' hne)

/-- Paper: "Only $\ela_1$ and~$\elc_2$ can lose close witnesses."

If a surviving element `a` is close to a deleted element `w`, then `a = a₁` and `w = a₂`, or
`a = c₂` and `w = c₁`.

Paper uses: none -/
theorem Shrink.step15 (𝔄 : Model χ χs A) (a₁ a₂ c₁ c₂ : A) (h₁ : succOf 𝔄.le₂ a₁ a₂)
    (h₂ : succOf 𝔄.le₂ c₁ c₂) (a w : A) (ha : ¬ (𝔄.le₂ a₂ a ∧ strict 𝔄.le₂ a c₂))
    (hw : 𝔄.le₂ a₂ w ∧ strict 𝔄.le₂ w c₂) (hcl : Close O 𝔄.str a w) :
    (a = a₁ ∧ w = a₂) ∨ (a = c₂ ∧ w = c₁) := by
  let _i : LinearOrder A := Shrink.linOrd 𝔄.le₂_linear
  obtain ⟨_, i, hi, hS⟩ := hcl
  have hi2 : i = 2 := (Shrink.succ_mem_O_iff i).mp hi
  subst hi2
  rw [𝔄.le₂_succ] at hS
  have h₁a : a₁ < a₂ := h₁.1
  have h₁b : ∀ c, ¬ (a₁ < c ∧ c < a₂) := fun c hc => h₁.2 ⟨c, hc⟩
  have h₂a : c₁ < c₂ := h₂.1
  have h₂b : ∀ c, ¬ (c₁ < c ∧ c < c₂) := fun c hc => h₂.2 ⟨c, hc⟩
  have ha' : ¬ (a₂ ≤ a ∧ a < c₂) := ha
  have hw1 : a₂ ≤ w := hw.1
  have hw2 : w < c₂ := hw.2
  rcases hS with hS | hS
  · have hS1 : a < w := hS.1
    have hS2 : ∀ c, ¬ (a < c ∧ c < w) := fun c hc => hS.2 ⟨c, hc⟩
    left
    have h1 : a < a₂ := by
      by_contra hcon
      exact ha' ⟨not_lt.mp hcon, by order⟩
    have h2 : w = a₂ := by
      by_contra hcon
      exact hS2 a₂ ⟨h1, lt_of_le_of_ne hw1 (Ne.symm hcon)⟩
    have h3 : a = a₁ := by
      by_contra hcon
      rcases lt_or_gt_of_ne hcon with h | h
      · exact hS2 a₁ ⟨h, by order⟩
      · exact h₁b a ⟨h, h1⟩
    exact ⟨h3, h2⟩
  · have hS1 : w < a := hS.1
    have hS2 : ∀ c, ¬ (w < c ∧ c < a) := fun c hc => hS.2 ⟨c, hc⟩
    right
    have h1 : a ≤ c₂ := by
      by_contra hcon
      exact hS2 c₂ ⟨hw2, not_le.mp hcon⟩
    have h2 : a = c₂ := by
      by_contra hcon
      exact ha' ⟨by order, lt_of_le_of_ne h1 hcon⟩
    have h3 : w = c₁ := by
      by_contra hcon
      rcases lt_or_gt_of_ne hcon with h | h
      · exact hS2 c₁ ⟨h, by order⟩
      · exact h₂b w ⟨h, hw2⟩
    exact ⟨h2, h3⟩

/-- Paper: "Thus $\strC \models \varphi$,"

By the three conditions: `ℭ` is ordered, its types entail `χ`, and every element has its
witnesses.
The sentence cites no result; `Paper uses` is a reading: "Thus `ℭ ⊨ φ`" rests on the
observation that the three conditions give a model of a sentence in Scott normal form.

Paper uses: Lax238815.ThreeConditions.three_conditions -/
theorem Shrink.step16 (hφ : IsNormalForm O χ χs) {C : Type} [Finite C] [Nonempty C]
    (ℭ : Struct ν κ C) (hord : Ordered O ℭ) (hχ : TypesEntail ℭ χ)
    (hw : ∀ a, ∃ w : Fin m → C, Witnesses ℭ χs a w) : ℭ.Models (scott χ χs) := by
  exact ((Lax238815.ThreeConditions.three_conditions O χ χs hφ ℭ).mpr ⟨hord, hχ, hw⟩).2

/-- Paper: "and $\strC$ and~$\rmW$ meet the assumptions of the lemma."

The set `W` contains no deleted element, so it is a set of elements of `ℭ` of the same size,
and it contains the bottommost and the topmost element of `ℭ`. (That it contains the remote
witnesses in `ℭ` is shown with the choice of the new witnesses.)

Paper uses: none -/
theorem Shrink.step17 (𝔄 : Model χ χs A) (W : Set A)
    (hbot : ∀ b, 𝔄.Bottommost b → b ∈ W) (htop : ∀ b, 𝔄.Topmost b → b ∈ W) (a₁ a₂ c₂ : A)
    (h : strict 𝔄.le₂ a₁ a₂) (hW : ∀ a, 𝔄.le₂ a₂ a → strict 𝔄.le₂ a c₂ → a ∉ W) :
    {a : Shrink.Kept 𝔄 a₂ c₂ | a.1 ∈ W}.ncard = W.ncard ∧
      (∀ b : Shrink.Kept 𝔄 a₂ c₂, (∀ a : Shrink.Kept 𝔄 a₂ c₂, 𝔄.le₂ b.1 a.1) → b.1 ∈ W) ∧
      ∀ b : Shrink.Kept 𝔄 a₂ c₂, (∀ a : Shrink.Kept 𝔄 a₂ c₂, 𝔄.le₂ a.1 b.1) → b.1 ∈ W := by
  refine ⟨?_, ?_, ?_⟩
  · have himg : Subtype.val '' {a : Shrink.Kept 𝔄 a₂ c₂ | a.1 ∈ W} = W := by
      ext w
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hw
        exact ⟨⟨w, fun hd => hW w hd.1 hd.2 hw⟩, hw, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  · intro b hb
    apply hbot
    intro a
    by_cases ha : 𝔄.le₂ a₂ a ∧ strict 𝔄.le₂ a c₂
    · exact 𝔄.le₂_linear.trans _ _ _
        (𝔄.le₂_linear.trans _ _ _ (hb ⟨a₁, fun h' => h.2 h'.1⟩) h.1) ha.1
    · exact hb ⟨a, ha⟩
  · intro b hb
    apply htop
    intro a
    by_cases ha : 𝔄.le₂ a₂ a ∧ strict 𝔄.le₂ a c₂
    · exact 𝔄.le₂_linear.trans _ _ _ ha.2.1 (hb ⟨c₂, fun h' => h'.2.2 h'.2.1⟩)
    · exact hb ⟨a, ha⟩

/-- The paragraphs *Performing the cut* and *Nothing breaks*, up to "`ℭ` and `W` meet the
assumptions of the lemma". Here `a₁ = u_s`, `a₂ = u_{s+1}`, `c₁ = u_t` and `c₂ = u_{t+1}`:
`a₂` sits directly above `a₁` and `c₂` directly above `c₁`, `a₂ ⪯₂ c₁`, no element from `a₁`
to `c₂` is in `W`, the pairs `(a₁, a₂)` and `(c₁, c₂)` have the same `2`-type, and `(†)`
holds. The cut yields a model `ℭ` with fewer elements, with its order `⪯₂` and its witnesses,
and a set `W'` of its elements of the size of `W` that meets the assumptions of the lemma.
These paragraphs cite no result; `Paper uses` is a reading, through `Shrink.step14` and
`Shrink.step16`.

Paper uses: Lax238815.ThreeConditions.three_conditions -/
theorem Shrink.performing_the_cut [Finite A] [Nonempty A] (hφ : IsNormalForm O χ χs)
    (𝔄 : Model χ χs A) (W : Set A)
    (hbot : ∀ b, 𝔄.Bottommost b → b ∈ W) (htop : ∀ b, 𝔄.Topmost b → b ∈ W)
    (hrem : ∀ a i, 𝔄.RemoteWitness a i → 𝔄.wit a i ∈ W)
    (a₁ a₂ c₁ c₂ : A) (h₁ : succOf 𝔄.le₂ a₁ a₂) (h₂ : succOf 𝔄.le₂ c₁ c₂)
    (h₁₂ : 𝔄.le₂ a₂ c₁) (hW : ∀ a, 𝔄.le₂ a₁ a → 𝔄.le₂ a c₂ → a ∉ W)
    (hτ : tp2 O (scott χ χs) 𝔄.str a₁ a₂ = tp2 O (scott χ χs) 𝔄.str c₁ c₂)
    (hdag : (Shrink.Left 𝔄 a₂ a₁ ∧ Shrink.Left 𝔄 c₂ a₁) ∨
      (Shrink.Left 𝔄 a₁ a₂ ∧ Shrink.Left 𝔄 a₁ c₂)) :
    ∃ (C : Type) (_ : Finite C) (_ : Nonempty C) (ℭ : Model χ χs C) (W' : Set C),
      Nat.card C < Nat.card A ∧ W'.ncard = W.ncard ∧
      (∀ b, ℭ.Bottommost b → b ∈ W') ∧ (∀ b, ℭ.Topmost b → b ∈ W') ∧
      (∀ a i, ℭ.RemoteWitness a i → ℭ.wit a i ∈ W') := by
  -- not in the paper: a₁ ≺₂ a₂ ⪯₂ c₁ ≺₂ c₂, so a₁ ≠ a₂, a₂ ≺₂ c₂, a₁ ≺₂ c₂ and a₁ ≠ c₂
  have hne₁₂ : a₁ ≠ a₂ := fun e => h₁.1.2 (e ▸ 𝔄.le₂_linear.refl a₁)
  have hbelow : strict 𝔄.le₂ a₂ c₂ ∧ strict 𝔄.le₂ a₁ c₂ := Shrink.below 𝔄 a₁ a₂ c₁ c₂ h₁ h₂ h₁₂
  have hne : a₁ ≠ c₂ := fun e => hbelow.2.2 (e ▸ 𝔄.le₂_linear.refl a₁)
  -- paper: "Let ℭ arise from 𝔄 by deleting every u with a₂ ⪯₂ u ≺₂ c₂ and setting
  -- tp^ℭ(a₁, c₂) := τ_s, inheriting all else from 𝔄."
  -- The structure ℭ is `Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1`, on the surviving elements.
  -- not in the paper: a₁ and c₂ survive
  have hk₁ : ¬ (𝔄.le₂ a₂ a₁ ∧ strict 𝔄.le₂ a₁ c₂) := fun h => h₁.1.2 h.1
  have hk₂ : ¬ (𝔄.le₂ a₂ c₂ ∧ strict 𝔄.le₂ c₂ c₂) := fun h => h.2.2 h.2.1
  -- not in the paper: "inheriting all else from 𝔄" is a fact here, as ℭ is given by its
  -- relations: the 1-types, and the 2-types of the other pairs
  have hinh₁ : ∀ a : Shrink.Kept 𝔄 a₂ c₂,
      tp1 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) a = tp1 O (scott χ χs) 𝔄.str a.1 :=
    fun a => Shrink.cut_inherits_one hφ 𝔄 a₁ a₂ c₂ h₁.1 hne a
  have hinh : ∀ a b : Shrink.Kept 𝔄 a₂ c₂, ¬ (a.1 = a₁ ∧ b.1 = c₂) → ¬ (a.1 = c₂ ∧ b.1 = a₁) →
      tp2 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) a b =
        tp2 O (scott χ χs) 𝔄.str a.1 b.1 :=
    fun a b hab hba => Shrink.cut_inherits hφ 𝔄 a₁ a₂ c₂ h₁.1 hne a b hab hba
  -- paper: "Now c₂ sits directly above a₁, and no other pair changes its closeness."
  have hsucc : ∀ a b : Shrink.Kept 𝔄 a₂ c₂,
      succOf (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) a b ↔
        succOf 𝔄.le₂ a.1 b.1 ∨ (a.1 = a₁ ∧ b.1 = c₂) :=
    fun a b => Shrink.step9 𝔄 a₁ a₂ c₁ c₂ h₁ h₂ h₁₂ a b
  -- paper: "The type τ_s contains S₂(x, y), as u_{s+1} sits directly above u_s."
  have hS : (Atom.ord (OrdSym.succ 2) Term.x Term.y : Atom ν κ) ∈
      tp2 O (scott χ χs) 𝔄.str a₁ a₂ := Shrink.step10 𝔄 a₁ a₂ h₁
  -- paper: "It agrees with the 1-types of a₁ and c₂, as τ_s = τ_t."
  have h1tp : (∀ α ∈ sigAtoms O (scott χ χs) {Var.x},
        α ∈ tp2 O (scott χ χs) 𝔄.str a₁ a₂ ↔ 𝔄.str.HoldsAtom (asg a₁ a₁) α) ∧
      ∀ α ∈ sigAtoms O (scott χ χs) {Var.y},
        α ∈ tp2 O (scott χ χs) 𝔄.str a₁ a₂ ↔ 𝔄.str.HoldsAtom (asg c₂ c₂) α :=
    Shrink.step11 𝔄 a₁ a₂ c₁ c₂ hτ
  -- paper: "It places y to the right of x exactly when a₂ lies to the right of a₁, i.e.
  -- by (†), exactly when c₂ does."
  have hside : (PlacesRight (tp2 O (scott χ χs) 𝔄.str a₁ a₂) ↔ Shrink.Left 𝔄 a₁ a₂) ∧
      (Shrink.Left 𝔄 a₁ a₂ ↔ Shrink.Left 𝔄 a₁ c₂) := Shrink.step12 𝔄 a₁ a₂ c₂ hne₁₂ hdag
  -- not in the paper: "setting tp^ℭ(a₁, c₂) := τ_s" is a fact here, as ℭ is given by its
  -- relations; it follows from the last three facts. The pair (c₂, a₁) then has the type
  -- of (a₂, a₁).
  have htp : tp2 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩ =
      tp2 O (scott χ χs) 𝔄.str a₁ a₂ :=
    Shrink.cut_realises hφ 𝔄 a₁ a₂ c₂ h₁.1 hbelow.2 hk₁ hk₂ hS h1tp hside
  have htp' : tp2 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) ⟨c₂, hk₂⟩ ⟨a₁, hk₁⟩ =
      tp2 O (scott χ χs) 𝔄.str a₂ a₁ := Shrink.tp2_swap _ _ _ _ _ _ _ htp
  -- paper: "So ℭ is ordered."
  -- By the sentence on closeness, S₂ of ℭ is the successor relation of ⪯₂ on the surviving
  -- elements.
  have hord : Ordered O (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) ∧
      IsLinOrd (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) ∧
      (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1).ord (OrdSym.succ 2) =
        succOf (fun a b : Shrink.Kept 𝔄 a₂ c₂ => 𝔄.le₂ a.1 b.1) :=
    Shrink.step13 𝔄 a₁ a₂ c₂ h₁.1 hsucc
  -- paper: "Every 1-type and every 2-type realised in ℭ is realised in 𝔄, and thus
  -- entails χ."
  have hreal : ∀ a b : Shrink.Kept 𝔄 a₂ c₂, a ≠ b → ∃ a' b' : A, a' ≠ b' ∧
      tp2 O (scott χ χs) (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) a b =
        tp2 O (scott χ χs) 𝔄.str a' b' := by
    intro a b hab
    by_cases hab₁ : a.1 = a₁ ∧ b.1 = c₂
    · -- the pair (a₁, c₂) realises τ_s, the type of (a₁, a₂)
      obtain ⟨rfl, rfl⟩ : a = ⟨a₁, hk₁⟩ ∧ b = ⟨c₂, hk₂⟩ :=
        ⟨Subtype.ext hab₁.1, Subtype.ext hab₁.2⟩
      exact ⟨a₁, a₂, hne₁₂, htp⟩
    · by_cases hab₂ : a.1 = c₂ ∧ b.1 = a₁
      · -- the pair (c₂, a₁) realises the type of (a₂, a₁)
        obtain ⟨rfl, rfl⟩ : a = ⟨c₂, hk₂⟩ ∧ b = ⟨a₁, hk₁⟩ :=
          ⟨Subtype.ext hab₂.1, Subtype.ext hab₂.2⟩
        exact ⟨a₂, a₁, hne₁₂.symm, htp'⟩
      · -- every other pair keeps its type
        exact ⟨a.1, b.1, fun e => hab (Subtype.ext e), hinh a b hab₁ hab₂⟩
  have hχ : TypesEntail (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) χ :=
    Shrink.step14 hφ 𝔄 _ (fun a => ⟨a.1, hinh₁ a⟩) hreal
  -- paper: "Remote witnesses lie in W, which contains neither a₁ nor c₂ nor any deleted
  -- element."
  have hremW : ∀ a i, 𝔄.RemoteWitness a i → 𝔄.wit a i ≠ a₁ ∧ 𝔄.wit a i ≠ c₂ ∧
      ¬ (𝔄.le₂ a₂ (𝔄.wit a i) ∧ strict 𝔄.le₂ (𝔄.wit a i) c₂) := by
    intro a i hr
    have hw : 𝔄.wit a i ∈ W := hrem a i hr
    exact ⟨fun e => hW a₁ (𝔄.le₂_linear.refl a₁) hbelow.2.1 (e ▸ hw),
      fun e => hW c₂ hbelow.2.1 (𝔄.le₂_linear.refl c₂) (e ▸ hw),
      fun hd => hW _ (𝔄.le₂_linear.trans _ _ _ h₁.1.1 hd.1) hd.2.1 hw⟩
  -- paper: "So they survive and serve the same demands."
  have hsurv : ∀ (a : Shrink.Kept 𝔄 a₂ c₂) (i : Fin m) (hr : 𝔄.RemoteWitness a.1 i),
      (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1).Sat
        (asg a ⟨𝔄.wit a.1 i, (hremW a.1 i hr).2.2⟩) (χs i) :=
    fun a i hr => ((Shrink.type_decides hφ _ 𝔄.str _ _ _ _
      (hinh a ⟨𝔄.wit a.1 i, (hremW a.1 i hr).2.2⟩ (fun e => (hremW a.1 i hr).2.1 e.2)
        (fun e => (hremW a.1 i hr).1 e.2))).2 i).mpr (𝔄.wit_sat a.1 i)
  -- paper: "Only a₁ and c₂ can lose close witnesses."
  have hlose : ∀ a w : A, ¬ (𝔄.le₂ a₂ a ∧ strict 𝔄.le₂ a c₂) →
      𝔄.le₂ a₂ w ∧ strict 𝔄.le₂ w c₂ → Close O 𝔄.str a w →
      (a = a₁ ∧ w = a₂) ∨ (a = c₂ ∧ w = c₁) :=
    fun a w ha hw hcl => Shrink.step15 𝔄 a₁ a₂ c₁ c₂ h₁ h₂ a w ha hw hcl
  -- paper: "Since (a₁, c₂) now realises τ_s = τ_t, the element c₂ replaces a₂ as a witness
  -- of a₁, and a₁ replaces c₁ as a witness of c₂."
  have hrepl : (∀ i, 𝔄.wit a₁ i = a₂ →
        (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1).Sat (asg ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩) (χs i)) ∧
      ∀ i, 𝔄.wit c₂ i = c₁ →
        (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1).Sat (asg ⟨c₂, hk₂⟩ ⟨a₁, hk₁⟩) (χs i) :=
    ⟨fun i hi => ((Shrink.type_decides hφ _ 𝔄.str _ _ _ _ htp).2 i).mpr
        (hi ▸ 𝔄.wit_sat a₁ i),
      fun i hi => ((Shrink.type_decides hφ _ 𝔄.str _ _ _ _
        (htp'.trans (Shrink.tp2_swap _ _ _ _ _ _ _ hτ))).2 i).mpr (hi ▸ 𝔄.wit_sat c₂ i)⟩
  -- not in the paper: the new witnesses, assembled from the last four sentences: a remote
  -- witness is kept; a close witness is kept if it survives, and replaced as above if it is
  -- deleted. A new witness that is remote is in W.
  have hclose : Close O (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) ⟨a₁, hk₁⟩ ⟨c₂, hk₂⟩ ∧
      Close O (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) ⟨c₂, hk₂⟩ ⟨a₁, hk₁⟩ :=
    Shrink.cut_close 𝔄 a₁ a₂ c₂ h₁.1 hne hk₁ hk₂
  have hwit : ∀ (a : Shrink.Kept 𝔄 a₂ c₂) (i : Fin m), ∃ w : Shrink.Kept 𝔄 a₂ c₂,
      w ≠ a ∧ (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1).Sat (asg a w) (χs i) ∧
        (Remote O (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) a w → w.1 ∈ W) := by
    intro a i
    by_cases hr : 𝔄.RemoteWitness a.1 i
    · -- a remote witness survives
      exact ⟨⟨𝔄.wit a.1 i, (hremW a.1 i hr).2.2⟩,
        fun e => 𝔄.wit_ne a.1 i (congrArg Subtype.val e), hsurv a i hr,
        fun _ => hrem a.1 i hr⟩
    · -- a close witness
      have hcl : Close O 𝔄.str a.1 (𝔄.wit a.1 i) :=
        Classical.not_not.mp fun hc => hr ⟨(𝔄.wit_ne a.1 i).symm, hc⟩
      by_cases hd : 𝔄.le₂ a₂ (𝔄.wit a.1 i) ∧ strict 𝔄.le₂ (𝔄.wit a.1 i) c₂
      · rcases hlose a.1 (𝔄.wit a.1 i) a.2 hd hcl with ⟨ha, hw⟩ | ⟨ha, hw⟩
        · -- c₂ replaces a₂ as a witness of a₁
          obtain rfl : a = ⟨a₁, hk₁⟩ := Subtype.ext ha
          exact ⟨⟨c₂, hk₂⟩, fun e => hne (congrArg Subtype.val e).symm, hrepl.1 i hw,
            fun hrm => (hrm.2 hclose.1).elim⟩
        · -- a₁ replaces c₁ as a witness of c₂
          obtain rfl : a = ⟨c₂, hk₂⟩ := Subtype.ext ha
          exact ⟨⟨a₁, hk₁⟩, fun e => hne (congrArg Subtype.val e), hrepl.2 i hw,
            fun hrm => (hrm.2 hclose.2).elim⟩
      · -- a close witness that survives stays a close witness
        have hkept : Close O (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1) a ⟨𝔄.wit a.1 i, hd⟩ ∧
            ¬ (a.1 = a₁ ∧ 𝔄.wit a.1 i = c₂) ∧ ¬ (a.1 = c₂ ∧ 𝔄.wit a.1 i = a₁) :=
          Shrink.close_kept 𝔄 a₁ a₂ c₂ h₁.1 hbelow.1 a ⟨𝔄.wit a.1 i, hd⟩ hcl
        exact ⟨⟨𝔄.wit a.1 i, hd⟩, fun e => 𝔄.wit_ne a.1 i (congrArg Subtype.val e),
          ((Shrink.type_decides hφ _ 𝔄.str _ _ _ _
            (hinh a ⟨𝔄.wit a.1 i, hd⟩ hkept.2.1 hkept.2.2)).2 i).mpr (𝔄.wit_sat a.1 i),
          fun hrm => (hrm.2 hkept.1).elim⟩
  choose wit' hwit' using hwit
  -- not in the paper: ℭ is nonempty, as a₁ survives
  have hnonempty : Nonempty (Shrink.Kept 𝔄 a₂ c₂) := ⟨⟨a₁, hk₁⟩⟩
  -- paper: "Thus ℭ ⊨ φ, and ℭ and W meet the assumptions of the lemma."
  have hmod : (Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1).Models (scott χ χs) :=
    @Shrink.step16 _ _ _ _ _ hφ _ inferInstance hnonempty _ hord.1 hχ
      (fun a => ⟨wit' a, fun i => ⟨(hwit' a i).1, (hwit' a i).2.1⟩⟩)
  have hmeet : {a : Shrink.Kept 𝔄 a₂ c₂ | a.1 ∈ W}.ncard = W.ncard ∧
      (∀ b : Shrink.Kept 𝔄 a₂ c₂, (∀ a : Shrink.Kept 𝔄 a₂ c₂, 𝔄.le₂ b.1 a.1) → b.1 ∈ W) ∧
      ∀ b : Shrink.Kept 𝔄 a₂ c₂, (∀ a : Shrink.Kept 𝔄 a₂ c₂, 𝔄.le₂ a.1 b.1) → b.1 ∈ W :=
    Shrink.step17 𝔄 W hbot htop a₁ a₂ c₂ h₁.1
      (fun a ha ha' => hW a (𝔄.le₂_linear.trans _ _ _ h₁.1.1 ha) ha'.1)
  -- not in the paper: ℭ has fewer elements than 𝔄
  have hcard : Nat.card (Shrink.Kept 𝔄 a₂ c₂) < Nat.card A :=
    Shrink.card_kept_lt 𝔄 a₂ c₂ hbelow.1
  exact ⟨Shrink.Kept 𝔄 a₂ c₂, inferInstance, hnonempty,
    { str := Shrink.cut 𝔄 a₁ a₂ c₂ h₁.1
      ordered := hord.1
      models := hmod
      le₂ := fun a b => 𝔄.le₂ a.1 b.1
      le₂_linear := hord.2.1
      le₂_succ := hord.2.2
      wit := wit'
      wit_ne := fun a i => (hwit' a i).1
      wit_sat := fun a i => (hwit' a i).2.1 },
    {a | a.1 ∈ W}, hcard, hmeet.1, hmeet.2.1, hmeet.2.2, fun a i hr => (hwit' a i).2.2 hr⟩

/-! ## The end of the proof -/

/-- Paper: "Then at most $|\rmW| + (|\rmW|{-}1)\big((\rmN_2{+}1)^2{-}1\big)$ ...
elements~remain."

Every element outside `W` lies between two `⪯₂`-consecutive members of `W`, there are at most
`|W| − 1` pairs of such members, and fewer than `K` elements lie between the two members of
each pair.

Paper uses: none -/
theorem Shrink.step18 [Finite A] (𝔄 : Model χ χs A) (W : Set A) (K : ℕ)
    (hgap : ∀ a, a ∉ W → ∃ b₁ b₂, Shrink.Consecutive 𝔄 W b₁ b₂ ∧ Shrink.Between 𝔄 b₁ b₂ a)
    (hshort : ∀ b₁ b₂ n u, Shrink.Consecutive 𝔄 W b₁ b₂ → Shrink.Enumerates 𝔄 b₁ b₂ n u →
      n < K) :
    Nat.card A ≤ W.ncard + (W.ncard - 1) * (K - 1) := by
  classical
  let _i : LinearOrder A := Shrink.linOrd 𝔄.le₂_linear
  have _f : Fintype A := Fintype.ofFinite A
  have hWf : (Finset.univ.filter (· ∈ W)).card = W.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp
  -- the elements above `b` and below every member of `W` above `b`
  let G : A → Finset A := fun b =>
    Finset.univ.filter (fun a => b < a ∧ ∀ w ∈ W, b < w → a < w)
  -- the members of `W` that have a member of `W` above them
  let W₀ : Finset A := (Finset.univ.filter (· ∈ W)).filter (fun b => ∃ w ∈ W, b < w)
  have hcover : (Finset.univ : Finset A) ⊆ Finset.univ.filter (· ∈ W) ∪ W₀.biUnion G := by
    intro a _
    by_cases ha : a ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    · obtain ⟨b₁, b₂, ⟨hb₁, hb₂, hb₁₂, hbW⟩, hab₁, hab₂⟩ := hgap a ha
      have hab₂' : a < b₂ := hab₂
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b₁, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩, b₂, hb₂, hb₁₂⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab₁, fun w hw hbw => ?_⟩
        by_contra hcon
        exact hbW w hw ⟨hbw, lt_of_le_of_lt (not_lt.mp hcon) hab₂'⟩
  have hG : ∀ b ∈ W₀, (G b).card ≤ K - 1 := by
    intro b hb
    obtain ⟨hb1, w, hw, hbw⟩ := Finset.mem_filter.mp hb
    have hbW : b ∈ W := (Finset.mem_filter.mp hb1).2
    obtain ⟨b₂, hb₂, hb₂min⟩ :=
      (Finset.univ.filter (fun w => w ∈ W ∧ b < w)).exists_min_image id
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hbw⟩⟩
    have hb₂' := (Finset.mem_filter.mp hb₂).2
    have hmin : ∀ w ∈ W, b < w → b₂ ≤ w := fun w hw hbw =>
      hb₂min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hbw⟩)
    have hcons : Shrink.Consecutive 𝔄 W b b₂ :=
      ⟨hbW, hb₂'.1, hb₂'.2, fun w hw hh => absurd (hmin w hw hh.1) (not_le.mpr hh.2)⟩
    have hGeq : ∀ a, a ∈ (↑(G b) : Set A) ↔ Shrink.Between 𝔄 b b₂ a := by
      intro a
      rw [Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2 b₂ hb₂'.1 hb₂'.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Finset.mem_univ _, h1, fun w hw hbw => lt_of_lt_of_le h2 (hmin w hw hbw)⟩
    have hA : Nonempty A := ⟨b⟩
    obtain ⟨u, hu1, hu2⟩ := Shrink.exists_enum (↑(G b) : Set A) (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hu1 hu2
    have hEn : Shrink.Enumerates 𝔄 b b₂ (G b).card u :=
      ⟨hu1, fun a => (hGeq a).symm.trans (hu2 a)⟩
    have hlt := hshort b b₂ _ u hcons hEn
    omega
  have hW₀ : W₀.card ≤ W.ncard - 1 := by
    by_cases hWe : (Finset.univ.filter (· ∈ W)).Nonempty
    · obtain ⟨top, htop, htopmax⟩ := (Finset.univ.filter (· ∈ W)).exists_max_image id hWe
      have hsub : W₀ ⊆ (Finset.univ.filter (· ∈ W)).erase top := by
        intro b hb
        obtain ⟨hb1, w, hw, hbw⟩ := Finset.mem_filter.mp hb
        refine Finset.mem_erase.mpr ⟨fun e => ?_, hb1⟩
        subst e
        exact absurd (htopmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
          (not_le.mpr hbw)
      calc W₀.card ≤ ((Finset.univ.filter (· ∈ W)).erase top).card := Finset.card_le_card hsub
        _ = (Finset.univ.filter (· ∈ W)).card - 1 := Finset.card_erase_of_mem htop
        _ = W.ncard - 1 := by rw [hWf]
    · have hempty : W₀ = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hWe
        exact Finset.filter_eq_empty_iff.mpr fun b hb => by rw [hWe] at hb; simp at hb
      rw [hempty]
      simp
  calc Nat.card A = (Finset.univ : Finset A).card := by
        rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (Finset.univ.filter (· ∈ W) ∪ W₀.biUnion G).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ.filter (· ∈ W)).card + (W₀.biUnion G).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter (· ∈ W)).card + ∑ b ∈ W₀, (G b).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (Finset.univ.filter (· ∈ W)).card + ∑ _b ∈ W₀, (K - 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum hG) _
    _ = (Finset.univ.filter (· ∈ W)).card + W₀.card * (K - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ W.ncard + (W.ncard - 1) * (K - 1) := by
        rw [hWf]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hW₀) _

/-- Paper: "$|\rmW| + (|\rmW|{-}1)\big((\rmN_2{+}1)^2{-}1\big) \leqslant
|\rmW| \cdot (\rmN_2{+}1)^2$"

Paper uses: none -/
theorem Shrink.step19 (w N : ℕ) : w + (w - 1) * ((N + 1) ^ 2 - 1) ≤ w * (N + 1) ^ 2 := by
  rcases w with _ | w
  · simp
  · obtain ⟨K, hK⟩ : ∃ K, (N + 1) ^ 2 = K + 1 :=
      ⟨(N + 1) ^ 2 - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    rw [hK]
    have h1 : (w + 1) * (K + 1) = (w + 1) + w * K + K := by ring
    simp only [Nat.add_sub_cancel]
    omega

end

/--
---
conclusion: Lax238815.Shrink.shrink
assumptions:
  - Lax238815.ThreeConditions.three_conditions
  - Lax238815.TypeCount.type_count
---
Between two `⪯₂`-consecutive members of `W` with at least `(N₂ + 1)²` elements in between, a
counting argument on ladders finds a cut; the cut deletes elements, keeps a model and keeps
the assumptions on `W`. Cuts are repeated, by induction on the number of elements, until at
most `|W| + (|W| − 1)((N₂ + 1)² − 1) ≤ |W| · (N₂ + 1)²` elements remain.
The paper's proof cites no result. `three_conditions` is a reading, through `Shrink.step14`
and `Shrink.step16`; `type_count` enters only through `Shrink.twoTypes_finite`, the finiteness
of `β_φ`, which the paper takes for granted.
-/
theorem Shrink {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (W : Set A)
    (hbot : ∀ b, 𝔄.Bottommost b → b ∈ W) (htop : ∀ b, 𝔄.Topmost b → b ∈ W)
    (hrem : ∀ a i, 𝔄.RemoteWitness a i → 𝔄.wit a i ∈ W) :
    ∃ (B : Type) (_ : Finite B) (_ : Nonempty B) (𝔅 : Struct ν κ B),
      Ordered O 𝔅 ∧ 𝔅.Models (scott χ χs) ∧
        Nat.card B ≤ W.ncard * (N₂ (scott χ χs) + 1) ^ 2 := by
  -- not in the paper: N₂ is the number of elements of the finite set β_φ
  have hfin : (twoTypes O (scott χ χs)).Finite := Shrink.twoTypes_finite hφ
  -- not in the paper: the repetition of cuts ("We repeat such cuts", below) is an induction
  -- on the number of elements; it ends as each cut deletes an element (card_kept_lt).
  suffices hrep : ∀ (k : ℕ) (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (W : Set A),
      Nat.card A = k → (∀ b, 𝔄.Bottommost b → b ∈ W) → (∀ b, 𝔄.Topmost b → b ∈ W) →
      (∀ a i, 𝔄.RemoteWitness a i → 𝔄.wit a i ∈ W) →
      ∃ (B : Type) (_ : Finite B) (_ : Nonempty B) (𝔅 : Struct ν κ B),
        Ordered O 𝔅 ∧ 𝔅.Models (scott χ χs) ∧
          Nat.card B ≤ W.ncard * (N₂ (scott χ χs) + 1) ^ 2 from
    hrep (Nat.card A) A 𝔄 W rfl hbot htop hrem
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A _ _ 𝔄 W hk hbot htop hrem
    -- paper: "As W contains the bottommost and the topmost element, every element outside W
    -- lies strictly between two ⪯₂-consecutive members of W."
    have hgap : ∀ a, a ∉ W →
        ∃ b₁ b₂, Shrink.Consecutive 𝔄 W b₁ b₂ ∧ Shrink.Between 𝔄 b₁ b₂ a :=
      Shrink.step1 𝔄 W hbot htop
    -- paper: "Fix such members b₁ ≺₂ b₂, let u_1 ≺₂ ⋯ ≺₂ u_n be the elements strictly
    -- between them, and suppose that n ≥ (N₂ + 1)²."
    by_cases hlong : ∃ (b₁ b₂ : A) (n : ℕ) (u : ℕ → A), Shrink.Consecutive 𝔄 W b₁ b₂ ∧
        Shrink.Enumerates 𝔄 b₁ b₂ n u ∧ (N₂ (scott χ χs) + 1) ^ 2 ≤ n
    · obtain ⟨b₁, b₂, n, u, hb, hu, hn⟩ := hlong
      -- the elements u_1, …, u_n are pairwise distinct
      have hu' : ∀ s t, 1 ≤ s → s < t → t ≤ n → u s ≠ u t :=
        fun s t hs hst htn e => (hu.1 s t hs hst htn).2 (e ▸ 𝔄.le₂_linear.refl (u s))
      -- not in the paper: N₂ ≥ 1, as b₁ and b₂ are distinct
      have hN : 1 ≤ N₂ (scott χ χs) :=
        Shrink.one_le_N₂ 𝔄 hfin b₁ b₂ fun e => hb.2.2.1.2 (e ▸ 𝔄.le₂_linear.refl b₁)
      -- paper: "For 1 ≤ s < n put τ_s := tp^𝔄(u_s, u_{s+1}). We shall delete u_{s+1}, …, u_t
      -- for some s < t and give (u_s, u_{t+1}) the 2-type τ_s. This respects 1-types if
      -- τ_s = τ_t, and it respects ⪯₁ if u_{s+1} and u_{t+1} lie on the same side of u_s (†)."
      -- Here τ_s is `Shrink.tau 𝔄 u s` and (†) is `Shrink.Dagger (Shrink.Left 𝔄) u s t`; the
      -- two claims are shown where the cut is performed, as Shrink.step11 and Shrink.step12.
      -- paper, paragraph "Finding a cut", and then: "So let s < t satisfy τ_s = τ_t and (†)."
      obtain ⟨s, t, hs, hst, htn, hτ, hdag⟩ := Shrink.finding_a_cut 𝔄 hfin n u hu' hN hn
      -- paper: "Put a₁ := u_s, a₂ := u_{s+1}, c₁ := u_t and c₂ := u_{t+1}, where possibly
      -- a₂ = c₁."
      -- not in the paper: what the cut uses of these four elements of the stretch
      have hstretch : succOf 𝔄.le₂ (u s) (u (s + 1)) ∧ succOf 𝔄.le₂ (u t) (u (t + 1)) ∧
          𝔄.le₂ (u (s + 1)) (u t) ∧
          ∀ a, 𝔄.le₂ (u s) a → 𝔄.le₂ a (u (t + 1)) → a ∉ W :=
        Shrink.stretch_facts 𝔄 W b₁ b₂ n u hb hu s t hs hst htn
      -- paper, from "Let ℭ arise from 𝔄 by deleting every u with a₂ ⪯₂ u ≺₂ c₂" to "Thus
      -- ℭ ⊨ φ, and ℭ and W meet the assumptions of the lemma."
      obtain ⟨C, hC, hC', ℭ, W', hcard, hncard, hbot', htop', hrem'⟩ :=
        Shrink.performing_the_cut hφ 𝔄 W hbot htop hrem (u s) (u (s + 1)) (u t) (u (t + 1))
          hstretch.1 hstretch.2.1 hstretch.2.2.1 hstretch.2.2.2 hτ hdag
      -- paper: "We repeat such cuts": the smaller model ℭ is shrunk by induction
      obtain ⟨B, hB, hB', 𝔅, hord, hmod, hle⟩ :=
        @ih (Nat.card C) (hk ▸ hcard) C hC hC' ℭ W' rfl hbot' htop' hrem'
      exact ⟨B, hB, hB', 𝔅, hord, hmod, hncard ▸ hle⟩
    · -- paper: "until fewer than (N₂ + 1)² elements lie between any two ⪯₂-consecutive
      -- members of W."
      have hshort : ∀ b₁ b₂ n u, Shrink.Consecutive 𝔄 W b₁ b₂ →
          Shrink.Enumerates 𝔄 b₁ b₂ n u → n < (N₂ (scott χ χs) + 1) ^ 2 :=
        fun b₁ b₂ n u hb hu => lt_of_not_ge fun hn => hlong ⟨b₁, b₂, n, u, hb, hu, hn⟩
      -- paper: "Then at most |W| + (|W| − 1)((N₂ + 1)² − 1) ≤ |W| · (N₂ + 1)² elements
      -- remain."
      have hcount : Nat.card A ≤ W.ncard * (N₂ (scott χ χs) + 1) ^ 2 :=
        calc Nat.card A
            ≤ W.ncard + (W.ncard - 1) * ((N₂ (scott χ χs) + 1) ^ 2 - 1) :=
              Shrink.step18 𝔄 W _ hgap hshort
          _ ≤ W.ncard * (N₂ (scott χ χs) + 1) ^ 2 := Shrink.step19 _ _
      exact ⟨A, inferInstance, inferInstance, 𝔄.str, 𝔄.ordered, 𝔄.models, hcount⟩

end Lax238815Proofs
