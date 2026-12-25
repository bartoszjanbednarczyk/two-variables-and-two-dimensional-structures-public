import Mathlib.Tactic
import Lax238815.Confine
import Lax238815.ThreeConditions
import Lax238815.TypeCount
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Confining the remote witnesses

Lemma 3.3: every model `𝔄` of a sentence in Scott normal form over `{⪯₁, S₂}` can be rewired,
on the same domain and with the same `1`-types, `⪯₁`, `⪯₂` and `S₂`, into a model `𝔅` in which
a set `W` of size `O(|φ|³ · N₁)` holds the bottommost and the topmost element and every remote
witness. The paper's proof collects the `m + 2` leftmost and the `m + 2` rightmost
realisations of every `1`-type, with the bottommost and the topmost element, in the royal
court `W₀`, and closes it under witnesses twice, which gives `W = W₀ ∪ W₁ ∪ W₂`. Every element
outside `W₀ ∪ W₁` then has its remote witnesses rebound, class by class, to elements of the
court of the same `1`-type and on the same `⪯₁`-side that are remote from it; the last part
checks that no witness is lost.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.FixedWitnesses
open Lax238815.ThreeConditions

variable {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} {A : Type}

/-- The `1`-type of `a` in the model `𝔄`. -/
abbrev Confine.tp (𝔄 : Model χ χs A) (a : A) : Set (Atom ν κ) :=
  tp1 O (scott χ χs) 𝔄.str a

/-- `v` lies on side `s` of `a`: to the right of `a` (`a ≺₁ v`) for `s = true`, and to the
left of `a` (`v ≺₁ a`) for `s = false`. -/
def Confine.Beyond (𝔄 : Model χ χs A) : Bool → A → A → Prop
  | true, a, v => strict (𝔄.str.ord (.le 1)) a v
  | false, a, v => strict (𝔄.str.ord (.le 1)) v a

/-- The number of realisations of the `1`-type of `b` that lie on side `s` of `b`. -/
noncomputable def Confine.rank (𝔄 : Model χ χs A) (s : Bool) (b : A) : ℕ :=
  {c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 s b c}.ncard

/-- `R_α`: the `m + 2` rightmost realisations of `α` for `s = true`, and the `m + 2`
leftmost ones for `s = false` (all realisations, if there are fewer than `m + 2`). -/
def Confine.extreme (𝔄 : Model χ χs A) (s : Bool) (α : Set (Atom ν κ)) : Set A :=
  {b | tp 𝔄 b = α ∧ rank 𝔄 s b < m + 2}

/-- The royal court `W₀`: the `m + 2` leftmost and the `m + 2` rightmost realisations of
every `1`-type, the bottommost and the topmost element. -/
def Confine.court (𝔄 : Model χ χs A) : Set A :=
  {b | (∃ s α, b ∈ extreme 𝔄 s α) ∨ 𝔄.Bottommost b ∨ 𝔄.Topmost b}

/-- `W₁`: the witnesses of the elements of `W₀` that lie outside `W₀`. -/
def Confine.W₁ (𝔄 : Model χ χs A) : Set A :=
  {w | w ∉ court 𝔄 ∧ ∃ b ∈ court 𝔄, ∃ i, w = 𝔄.wit b i}

/-- `W₂`: the witnesses of the elements of `W₁` that lie outside `W₀ ∪ W₁`. -/
def Confine.W₂ (𝔄 : Model χ χs A) : Set A :=
  {w | w ∉ court 𝔄 ∪ W₁ 𝔄 ∧ ∃ b ∈ W₁ 𝔄, ∃ i, w = 𝔄.wit b i}

/-- `W = W₀ ∪ W₁ ∪ W₂`. -/
def Confine.W (𝔄 : Model χ χs A) : Set A :=
  court 𝔄 ∪ W₁ 𝔄 ∪ W₂ 𝔄

/-- The class of `a` of `1`-type `α` on side `s`: the indices `i` whose witness `wᵢ` of `a`
is remote from `a`, has `1`-type `α` and lies on side `s` of `a`. -/
def Confine.cls (𝔄 : Model χ χs A) (a : A) (s : Bool) (α : Set (Atom ν κ)) : Set (Fin m) :=
  {i | 𝔄.RemoteWitness a i ∧ tp 𝔄 (𝔄.wit a i) = α ∧ Beyond 𝔄 s a (𝔄.wit a i)}

/-- The treatment of the class of `a` of `1`-type `α` on side `s` by the map `w ↦ v_w = f w`:
`f` is injective on the witnesses of the class; every target `v_w` lies in the court, is
remote from `a`, has `1`-type `α` and lies on side `s` of `a`; `v_w = w` if `α` has fewer
than `2m + 4` realisations, while `v_w` is among the `m + 2` realisations of `α` that lie
furthest on side `s` otherwise; and `v_w = w` if `w` is itself among these `m + 2`. So `f`
moves no witness of a class that is left alone. -/
def Confine.ClassMap (𝔄 : Model χ χs A) (a : A) (s : Bool) (α : Set (Atom ν κ))
    (f : A → A) : Prop :=
  Set.InjOn f (𝔄.wit a '' cls 𝔄 a s α) ∧
  (∀ i ∈ cls 𝔄 a s α, f (𝔄.wit a i) ∈ court 𝔄 ∧ Remote O 𝔄.str a (f (𝔄.wit a i)) ∧
    tp 𝔄 (f (𝔄.wit a i)) = α ∧ Beyond 𝔄 s a (f (𝔄.wit a i))) ∧
  (∀ i ∈ cls 𝔄 a s α,
    ({b | tp 𝔄 b = α}.ncard < 2 * m + 4 → f (𝔄.wit a i) = 𝔄.wit a i) ∧
    (¬ {b | tp 𝔄 b = α}.ncard < 2 * m + 4 → f (𝔄.wit a i) ∈ extreme 𝔄 s α)) ∧
  ∀ i ∈ cls 𝔄 a s α, 𝔄.wit a i ∈ extreme 𝔄 s α → f (𝔄.wit a i) = 𝔄.wit a i

open Classical in
/-- The `⪯₁`-side of `a` on which `w` lies: `true` if `w` is to the right of `a`. -/
noncomputable def Confine.sideOf (𝔄 : Model χ χs A) (a w : A) : Bool :=
  decide (Beyond 𝔄 true a w)

open Classical in
/-- The new witness of `a` for `χᵢ`, given the maps `w ↦ v_w` of all classes: it is `v_{wᵢ}`
if `a` lies outside `W₀ ∪ W₁` and its witness `wᵢ` is remote from `a`, and `wᵢ` otherwise. -/
noncomputable def Confine.newWit (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (a : A) (i : Fin m) : A :=
  if a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ 𝔄.RemoteWitness a i then
    f a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i)) (𝔄.wit a i)
  else 𝔄.wit a i

open Classical in
/-- The element whose pair with `a` gives the pair `(a, c)` its `2`-type in `𝔅`: an old
witness `wᵢ` of `a` with `c = v_{wᵢ}`, if `a` lies outside `W₀ ∪ W₁` and `c` is the new
witness of `a` for an index `i` whose old witness is remote from `a`; and `c` itself
otherwise. -/
noncomputable def Confine.src (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (a c : A) : A :=
  if h : ∃ i, (a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ 𝔄.RemoteWitness a i) ∧ c = newWit 𝔄 f a i then
    𝔄.wit a (Classical.choose h)
  else c

/-- The structure `𝔅`: it differs from `𝔄` only on pairs, where the binary predicates hold of
`(b, c)` in `𝔅` as they hold in `𝔄` of the pair that gives `(b, c)` its `2`-type. -/
noncomputable def Confine.rebound (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A) :
    Struct ν κ A where
  rel := fun P l => match l with
    | [b, c] => 𝔄.str.rel P [src 𝔄 f c b, src 𝔄 f b c]
    | _ => 𝔄.str.rel P l
  const := 𝔄.str.const
  ord := 𝔄.str.ord

/-- `⪯₁` is a linear order in a model. -/
theorem Confine.le_lin (𝔄 : Model χ χs A) : IsLinOrd (𝔄.str.ord (.le 1)) :=
  𝔄.ordered.1 1 (Or.inl rfl)

/-- An element does not lie on a side of itself. -/
theorem Confine.beyond_ne (𝔄 : Model χ χs A) {s : Bool} {a v : A} (h : Beyond 𝔄 s a v) :
    a ≠ v := by
  rintro rfl
  cases s <;> exact h.2 h.1

/-- Lying on side `s` is transitive. -/
theorem Confine.beyond_trans (𝔄 : Model χ χs A) {s : Bool} {a b c : A}
    (h₁ : Beyond 𝔄 s a b) (h₂ : Beyond 𝔄 s b c) : Beyond 𝔄 s a c := by
  have hl := le_lin 𝔄
  cases s
  · exact ⟨hl.trans _ _ _ h₂.1 h₁.1, fun h => h₁.2 (hl.trans _ _ _ h h₂.1)⟩
  · exact ⟨hl.trans _ _ _ h₁.1 h₂.1, fun h => h₁.2 (hl.trans _ _ _ h₂.1 h)⟩

/-- Of two distinct elements, one lies on side `s` of the other. -/
theorem Confine.beyond_total (𝔄 : Model χ χs A) (s : Bool) {a b : A} (h : a ≠ b) :
    Beyond 𝔄 s a b ∨ Beyond 𝔄 s b a := by
  have hl := le_lin 𝔄
  have key : strict (𝔄.str.ord (.le 1)) a b ∨ strict (𝔄.str.ord (.le 1)) b a := by
    rcases hl.total a b with h₁ | h₁
    · exact Or.inl ⟨h₁, fun h₂ => h (hl.antisymm _ _ h₁ h₂)⟩
    · exact Or.inr ⟨h₁, fun h₂ => h (hl.antisymm _ _ h₂ h₁)⟩
  cases s
  · exact key.symm
  · exact key

/-- Among the realisations of one `1`-type, moving to side `s` lowers the rank. -/
theorem Confine.rank_lt [Finite A] (𝔄 : Model χ χs A) {s : Bool} {b c : A}
    (ht : tp 𝔄 b = tp 𝔄 c) (h : Beyond 𝔄 s b c) : rank 𝔄 s c < rank 𝔄 s b := by
  refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
  · rintro x ⟨hx, hcx⟩
    exact ⟨hx.trans ht.symm, beyond_trans 𝔄 h hcx⟩
  · intro hsub
    exact beyond_ne 𝔄 (hsub ⟨ht.symm, h⟩).2 rfl

/-- The rank is injective on the realisations of one `1`-type. -/
theorem Confine.rank_inj [Finite A] (𝔄 : Model χ χs A) {s : Bool} {b c : A}
    (ht : tp 𝔄 b = tp 𝔄 c) (h : rank 𝔄 s b = rank 𝔄 s c) : b = c := by
  by_contra hne
  rcases beyond_total 𝔄 s hne with h₁ | h₁
  · have := rank_lt 𝔄 ht h₁
    omega
  · have := rank_lt 𝔄 ht.symm h₁
    omega

/-- The realisations of the `1`-type of `b` are `b`, those to its right and those to its
left. -/
theorem Confine.count_eq [Finite A] (𝔄 : Model χ χs A) (b : A) :
    {c | tp 𝔄 c = tp 𝔄 b}.ncard = rank 𝔄 true b + rank 𝔄 false b + 1 := by
  have hset : {c | tp 𝔄 c = tp 𝔄 b} =
      ({c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 true b c} ∪
        {c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 false b c}) ∪ {b} := by
    ext c
    constructor
    · intro hc
      by_cases hbc : b = c
      · exact Or.inr hbc.symm
      · rcases beyond_total 𝔄 true hbc with h | h
        · exact Or.inl (Or.inl ⟨hc, h⟩)
        · exact Or.inl (Or.inr ⟨hc, h⟩)
    · rintro ((h | h) | h)
      · exact h.1
      · exact h.1
      · exact congrArg (tp 𝔄) h
  have hd₁ : Disjoint {c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 true b c}
      {c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 false b c} :=
    Set.disjoint_left.mpr fun c h₁ h₂ => h₁.2.2 h₂.2.1
  have hd₂ : Disjoint ({c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 true b c} ∪
      {c | tp 𝔄 c = tp 𝔄 b ∧ Beyond 𝔄 false b c}) {b} :=
    Set.disjoint_singleton_right.mpr fun h =>
      h.elim (fun h => beyond_ne 𝔄 h.2 rfl) (fun h => beyond_ne 𝔄 h.2 rfl)
  rw [hset, Set.ncard_union_eq hd₂ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd₁ (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
  rfl

/-- An element is determined by its `1`-type and its rank. -/
theorem Confine.fiber_inj [Finite A] (𝔄 : Model χ χs A) (s : Bool) :
    Set.InjOn (fun b => (tp 𝔄 b, rank 𝔄 s b)) (Set.univ : Set A) := by
  intro b _ c _ h
  exact rank_inj 𝔄 (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- If `α` has at least `m + 2` realisations, then `R_α` has at least `m + 2` elements. -/
theorem Confine.extreme_card [Finite A] (𝔄 : Model χ χs A) (s : Bool) (α : Set (Atom ν κ))
    (h : m + 2 ≤ {b | tp 𝔄 b = α}.ncard) : m + 2 ≤ (extreme 𝔄 s α).ncard := by
  have hmaps : ∀ b, tp 𝔄 b = α →
      rank 𝔄 s b ∈ (Finset.range {b | tp 𝔄 b = α}.ncard : Set ℕ) := by
    intro b hb
    simp only [Finset.coe_range, Set.mem_Iio]
    refine Set.ncard_lt_ncard ⟨fun x hx => hx.1.trans hb, fun hsub => ?_⟩ (Set.toFinite _)
    exact beyond_ne 𝔄 (hsub hb).2 rfl
  have hinj : Set.InjOn (rank 𝔄 s) {b | tp 𝔄 b = α} :=
    fun b hb c hc h => rank_inj 𝔄 (hb.trans hc.symm) h
  have himg : rank 𝔄 s '' {b | tp 𝔄 b = α} =
      (Finset.range {b | tp 𝔄 b = α}.ncard : Set ℕ) := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨b, hb, rfl⟩
      exact hmaps b hb
    · rw [Set.ncard_coe_finset, Finset.card_range, Set.InjOn.ncard_image hinj]
    · exact Finset.finite_toSet _
  have hsub : (Finset.range (m + 2) : Set ℕ) ⊆ rank 𝔄 s '' extreme 𝔄 s α := by
    intro k hk
    have hk₀ : k < m + 2 := by simpa using hk
    have hk' : k ∈ rank 𝔄 s '' {b | tp 𝔄 b = α} := by
      rw [himg]
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    obtain ⟨b, hb, rfl⟩ := hk'
    exact ⟨b, ⟨hb, hk₀⟩, rfl⟩
  calc m + 2 = (Finset.range (m + 2) : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_range]
    _ ≤ (rank 𝔄 s '' extreme 𝔄 s α).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ := Set.ncard_image_le (Set.toFinite _)

/-- At most two elements are close to a given one. -/
theorem Confine.close_card [Finite A] (𝔄 : Model χ χs A) (a : A) :
    {v | Close O 𝔄.str a v}.ncard ≤ 2 := by
  have hsub : {v | Close O 𝔄.str a v} ⊆
      {v | succOf 𝔄.le₂ a v} ∪ {v | succOf 𝔄.le₂ v a} := by
    rintro v ⟨_, i, hi, h⟩
    have hi2 : i = 2 := by simpa [O] using hi
    subst hi2
    rw [𝔄.le₂_succ] at h
    exact h
  have h1 : {v | succOf 𝔄.le₂ a v}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr
      fun v hv v' hv' => FormulaFacts.succ_unique 𝔄.le₂_linear hv hv'
  have h2 : {v | succOf 𝔄.le₂ v a}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr
      fun v hv v' hv' => FormulaFacts.pred_unique 𝔄.le₂_linear hv hv'
  have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h4 := Set.ncard_union_le {v | succOf 𝔄.le₂ a v} {v | succOf 𝔄.le₂ v a}
  omega

/-- A conjunction of formulas is at least as long as the list of its conjuncts. -/
theorem Confine.length_le_size_bigAnd (l : List (Formula ν κ)) :
    l.length ≤ (Formula.bigAnd l).size := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons φ l ih =>
    simp only [List.length_cons, Formula.bigAnd, Formula.size]
    omega

/-- The number `m` of existential conjuncts is at most the size of the sentence. -/
theorem Confine.conjuncts_le_size (χ : Formula ν κ) (χs : Fin m → Formula ν κ) :
    m ≤ (scott χ χs).size := by
  have h := length_le_size_bigAnd (List.ofFn fun i =>
    Formula.all Var.x (Formula.ex Var.y
      (Formula.and (Formula.neg (Formula.eq Term.x Term.y)) (χs i))))
  rw [List.length_ofFn] at h
  simp only [scott, Formula.size]
  omega

/-- A pair `(a, c)` is touched only if `a` lies outside `W₀ ∪ W₁` and `c` is its new witness
for an index whose old witness is remote; the pair then takes its `2`-type from the pair of
`a` and that old witness. -/
theorem Confine.src_spec (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A) {a c : A}
    (h : src 𝔄 f a c ≠ c) :
    ∃ j, a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ 𝔄.RemoteWitness a j ∧ c = newWit 𝔄 f a j ∧
      src 𝔄 f a c = 𝔄.wit a j := by
  classical
  by_cases hex : ∃ i, (a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ 𝔄.RemoteWitness a i) ∧ c = newWit 𝔄 f a i
  · have hs : src 𝔄 f a c = 𝔄.wit a (Classical.choose hex) := dif_pos hex
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := Classical.choose_spec hex
    exact ⟨_, h₁, h₂, h₃, hs⟩
  · exact absurd (dif_neg hex) h

/-- The new witness for an index whose old witness is remote is the target `v_w`. -/
theorem Confine.newWit_pos (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A) {a : A}
    {i : Fin m} (ha : a ∉ court 𝔄 ∪ W₁ 𝔄) (hi : 𝔄.RemoteWitness a i) :
    newWit 𝔄 f a i = f a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i)) (𝔄.wit a i) :=
  if_pos ⟨ha, hi⟩

/-- The new witness for an index whose old witness is remote lies in the court, is remote,
and has the `1`-type and the side of the old witness. -/
theorem Confine.newWit_class (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (hf : ∀ a, a ∉ court 𝔄 ∪ W₁ 𝔄 → ∀ s α, ClassMap 𝔄 a s α (f a s α))
    (hsplit : ∀ a i, 𝔄.RemoteWitness a i →
      i ∈ cls 𝔄 a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i)))
    {a : A} {i : Fin m} (ha : a ∉ court 𝔄 ∪ W₁ 𝔄) (hi : 𝔄.RemoteWitness a i) :
    newWit 𝔄 f a i ∈ court 𝔄 ∧ Remote O 𝔄.str a (newWit 𝔄 f a i) ∧
      tp 𝔄 (newWit 𝔄 f a i) = tp 𝔄 (𝔄.wit a i) ∧
      Beyond 𝔄 (sideOf 𝔄 a (𝔄.wit a i)) a (newWit 𝔄 f a i) := by
  rw [newWit_pos 𝔄 f ha hi]
  exact (hf a ha _ _).2.1 i (hsplit a i hi)

/-- The terms of `𝔅` have the values that they have in `𝔄`. -/
theorem Confine.val_rebound (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (g : Var → A) (t : Term κ) : (rebound 𝔄 f).val g t = 𝔄.str.val g t := by
  cases t <;> rfl

/-- An atom over the signature of a sentence in normal form has no constants. -/
theorem Confine.term_var (hnf : IsNormalForm O χ χs) {α : Atom ν κ} {V : Set Var}
    (hα : α ∈ sigAtoms O (scott χ χs) V) {t : Term κ} (ht : t ∈ α.terms) :
    ∃ v, t = Term.var v := by
  cases t with
  | var v => exact ⟨v, rfl⟩
  | const c =>
    have hc : c ∈ (scott χ χs).consts := hα.2.1 ⟨_, ht, rfl⟩
    rw [hnf.2.2.2.1] at hc
    exact False.elim hc

/-- If the pair `(a, a)` is not touched, the predicates hold of a tuple `(a, …, a)` in `𝔅` as
they hold of it in `𝔄`. -/
theorem Confine.rebound_rel_replicate (𝔄 : Model χ χs A)
    (f : A → Bool → Set (Atom ν κ) → A → A) (P : ν) {a : A} (h : src 𝔄 f a a = a) (n : ℕ) :
    (rebound 𝔄 f).rel P (List.replicate n a) ↔ 𝔄.str.rel P (List.replicate n a) := by
  rcases n with _ | _ | _ | n
  · exact Iff.rfl
  · exact Iff.rfl
  · show 𝔄.str.rel P [src 𝔄 f a a, src 𝔄 f a a] ↔ 𝔄.str.rel P [a, a]
    rw [h]
  · exact Iff.rfl

/-- Elements of the same `1`-type satisfy the same atoms in `x` over the signature. -/
theorem Confine.holds_of_tp (𝔄 : Model χ χs A) {q w : A} (h : tp 𝔄 q = tp 𝔄 w)
    {β : Atom ν κ} (hβ : β ∈ sigAtoms O (scott χ χs) {Var.x}) :
    𝔄.str.HoldsAtom (asg q q) β ↔ 𝔄.str.HoldsAtom (asg w w) β := by
  have hmem := Set.ext_iff.mp h β
  exact ⟨fun hq => (hmem.mp ⟨hβ, hq⟩).2, fun hw => (hmem.mpr ⟨hβ, hw⟩).2⟩

/-- An atom all of whose terms are `x` is an atom in `x`. -/
theorem Confine.sig_of_terms (φ : Formula ν κ) {β : Atom ν κ} (hs : SymbolInSig O φ β)
    (ht : ∀ t ∈ β.terms, t = Term.x) : β ∈ sigAtoms O φ {Var.x} := by
  refine ⟨hs, ?_, ?_⟩
  · rintro c ⟨t, htm, hc⟩
    rw [ht t htm] at hc
    exact False.elim hc
  · rintro v ⟨t, htm, hv⟩
    rw [ht t htm] at hv
    exact hv

/-- A case distinction for a unary relation on an element that is `p` or `q`. -/
theorem Confine.iff_one {p q w : A} (hh : A → A) (hhp : hh p = p) (hhq : hh q = w)
    (R R' : A → Prop) (x : A) (hx : x = p ∨ x = q) (hp : R p ↔ R' p) (hq : R q ↔ R' w) :
    R x ↔ R' (hh x) := by
  rcases hx with hx | hx <;> rw [hx]
  · rw [hhp]
    exact hp
  · rw [hhq]
    exact hq

/-- A case distinction for a binary relation on two elements that are `p` or `q`. -/
theorem Confine.iff_two {p q w : A} (hh : A → A) (hhp : hh p = p) (hhq : hh q = w)
    (R R' : A → A → Prop) (x y : A) (hx : x = p ∨ x = q) (hy : y = p ∨ y = q)
    (hpp : R p p ↔ R' p p) (hpq : R p q ↔ R' p w) (hqp : R q p ↔ R' w p)
    (hqq : R q q ↔ R' w w) : R x y ↔ R' (hh x) (hh y) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · rw [hhp]
    exact hpp
  · rw [hhp, hhq]
    exact hpq
  · rw [hhq, hhp]
    exact hqp
  · rw [hhq]
    exact hqq

/-- The atoms at a pair of `𝔅` with values among `p` and `q`, where `(p, q)` takes its
`2`-type from `(p, w)` and no other pair among `p`, `q` is touched: they hold as in `𝔄` after
`q` is replaced by `w`. -/
theorem Confine.holdsAtom_rebound (hnf : IsNormalForm O χ χs) (𝔄 : Model χ χs A)
    (f : A → Bool → Set (Atom ν κ) → A → A) {p q w : A} (hh : A → A) (hhp : hh p = p)
    (hhq : hh q = w) (h1 : src 𝔄 f p q = w) (h2 : src 𝔄 f q p = p) (h3 : src 𝔄 f p p = p)
    (h4 : src 𝔄 f q q = q) (htp : tp 𝔄 q = tp 𝔄 w)
    (hord : ∀ o ∈ O, (𝔄.str.ord o p q ↔ 𝔄.str.ord o p w) ∧
      (𝔄.str.ord o q p ↔ 𝔄.str.ord o w p))
    (heq : p = q ↔ p = w) (g : Var → A) (hg : ∀ v, g v = p ∨ g v = q) (α : Atom ν κ)
    (hα : α ∈ sigAtoms O (scott χ χs) Set.univ) :
    (rebound 𝔄 f).HoldsAtom g α ↔ 𝔄.str.HoldsAtom (hh ∘ g) α := by
  cases α with
  | eq s t =>
    obtain ⟨v₁, rfl⟩ := term_var hnf hα (t := s) (List.mem_cons_self ..)
    obtain ⟨v₂, rfl⟩ := term_var hnf hα (t := t)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact iff_two hh hhp hhq (fun x y => x = y) (fun x y => x = y) (g v₁) (g v₂) (hg v₁)
      (hg v₂) Iff.rfl heq
      ⟨fun h => (heq.mp h.symm).symm, fun h => (heq.mpr h.symm).symm⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
  | ord o s t =>
    have ho : o ∈ O := hα.1
    obtain ⟨v₁, rfl⟩ := term_var hnf hα (t := s) (List.mem_cons_self ..)
    obtain ⟨v₂, rfl⟩ := term_var hnf hα (t := t)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact iff_two hh hhp hhq (𝔄.str.ord o) (𝔄.str.ord o) (g v₁) (g v₂) (hg v₁) (hg v₂)
      Iff.rfl (hord o ho).1 (hord o ho).2
      (holds_of_tp 𝔄 htp (β := Atom.ord o Term.x Term.x)
        (sig_of_terms _ ho (by simp [Atom.terms])))
  | rel P ts =>
    have hP : (P, ts.length) ∈ (scott χ χs).preds := hα.1
    have hlen : ts.length = 1 ∨ ts.length = 2 := hnf.2.2.2.2 _ hP
    rcases ts with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, ts⟩⟩⟩
    · simp at hlen
    · obtain ⟨v₁, rfl⟩ := term_var hnf hα (t := t₁) (List.mem_cons_self ..)
      exact iff_one hh hhp hhq (fun x => 𝔄.str.rel P [x]) (fun x => 𝔄.str.rel P [x]) (g v₁)
        (hg v₁) Iff.rfl
        (holds_of_tp 𝔄 htp (β := Atom.rel P [Term.x]) (sig_of_terms _ hP (by simp [Atom.terms])))
    · obtain ⟨v₁, rfl⟩ := term_var hnf hα (t := t₁) (List.mem_cons_self ..)
      obtain ⟨v₂, rfl⟩ := term_var hnf hα (t := t₂)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine iff_two hh hhp hhq (fun x y => 𝔄.str.rel P [src 𝔄 f y x, src 𝔄 f x y])
        (fun x y => 𝔄.str.rel P [x, y]) (g v₁) (g v₂) (hg v₁) (hg v₂) ?_ ?_ ?_ ?_
      · show 𝔄.str.rel P [src 𝔄 f p p, src 𝔄 f p p] ↔ 𝔄.str.rel P [p, p]
        rw [h3]
      · show 𝔄.str.rel P [src 𝔄 f q p, src 𝔄 f p q] ↔ 𝔄.str.rel P [p, w]
        rw [h1, h2]
      · show 𝔄.str.rel P [src 𝔄 f p q, src 𝔄 f q p] ↔ 𝔄.str.rel P [w, p]
        rw [h1, h2]
      · show 𝔄.str.rel P [src 𝔄 f q q, src 𝔄 f q q] ↔ 𝔄.str.rel P [w, w]
        rw [h4]
        exact holds_of_tp 𝔄 htp (β := Atom.rel P [Term.x, Term.x])
          (sig_of_terms _ hP (by simp [Atom.terms]))
    · simp at hlen

/-- The distinguished relations at a pair and at the pair from which it takes its `2`-type:
both pairs lie on the same side and are remote. -/
theorem Confine.ord_iff (𝔄 : Model χ χs A) {p q w : A} {s : Bool} (h₁ : Beyond 𝔄 s p q)
    (h₂ : Beyond 𝔄 s p w) (r₁ : Remote O 𝔄.str p q) (r₂ : Remote O 𝔄.str p w) :
    ∀ o ∈ O, (𝔄.str.ord o p q ↔ 𝔄.str.ord o p w) ∧ (𝔄.str.ord o q p ↔ 𝔄.str.ord o w p) := by
  intro o ho
  simp only [O, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl
  · cases s
    · exact ⟨iff_of_false h₁.2 h₂.2, iff_of_true h₁.1 h₂.1⟩
    · exact ⟨iff_of_true h₁.1 h₂.1, iff_of_false h₁.2 h₂.2⟩
  · have n₁ : ¬ (𝔄.str.ord (.succ 2) p q ∨ 𝔄.str.ord (.succ 2) q p) :=
      fun h => r₁.2 ⟨r₁.1, 2, Or.inr rfl, h⟩
    have n₂ : ¬ (𝔄.str.ord (.succ 2) p w ∨ 𝔄.str.ord (.succ 2) w p) :=
      fun h => r₂.2 ⟨r₂.1, 2, Or.inr rfl, h⟩
    exact ⟨iff_of_false (fun h => n₁ (Or.inl h)) (fun h => n₂ (Or.inl h)),
      iff_of_false (fun h => n₁ (Or.inr h)) (fun h => n₂ (Or.inr h))⟩

/-- The atoms of `χ` and of every `χᵢ` are atoms of the sentence. -/
theorem Confine.atoms_conjunct (χ : Formula ν κ) (χs : Fin m → Formula ν κ) {ψ : Formula ν κ}
    (hψ : ψ = χ ∨ ∃ i, ψ = χs i) : ψ.atoms ⊆ (scott χ χs).atoms := by
  rcases hψ with rfl | ⟨i, rfl⟩
  exacts [FormulaFacts.atoms_chi _ χs, FormulaFacts.atoms_chis _ χs i]

/-- Not in the paper: the number `N₁` is the size of a finite set, as the paper observes
where it defines `N₁` ("both exponential in `|φ|`").

Paper uses: Lax238815.TypeCount.type_count -/
theorem Confine.oneTypes_finite (hnf : IsNormalForm O χ χs) :
    (oneTypes O (scott χ χs)).Finite := by
  have hO : O.Finite := (Set.finite_singleton (OrdSym.succ 2)).insert (OrdSym.le 1)
  obtain ⟨c, h⟩ := Lax238815.TypeCount.type_count O hO
  exact (h (scott χ χs) ⟨m, χ, χs, hnf, rfl⟩).1

/-- Paper: "For each $1$-type~$\alpha$ realised in~$\strA$, the court~$\Wz$ collects the
$m{+}2$ leftmost and the $m{+}2$ rightmost realisations of~$\alpha$, or all of them if there
are fewer than~$2m{+}4$. It also contains the bottommost and the topmost element of~$\domA$,
so that $|\Wz| \leqslant 2(m{+}2)\rmN_1 + 2$."

Paper uses: none -/
theorem Confine.step1 [Finite A] [Nonempty A] (𝔄 : Model χ χs A)
    (hfin : (oneTypes O (scott χ χs)).Finite) :
    (court 𝔄).ncard ≤ 2 * (m + 2) * N₁ (scott χ χs) + 2 := by
  have hE : ∀ s : Bool, {b | rank 𝔄 s b < m + 2}.ncard ≤ N₁ (scott χ χs) * (m + 2) := by
    intro s
    have hmaps : ∀ b ∈ {b | rank 𝔄 s b < m + 2}, (tp 𝔄 b, rank 𝔄 s b) ∈
        oneTypes O (scott χ χs) ×ˢ (Finset.range (m + 2) : Set ℕ) := by
      intro b hb
      refine ⟨⟨A, inferInstance, inferInstance, 𝔄.str, b, 𝔄.ordered, rfl⟩, ?_⟩
      simpa using hb
    have hle := Set.ncard_le_ncard_of_injOn (fun b => (tp 𝔄 b, rank 𝔄 s b)) hmaps
      ((fiber_inj 𝔄 s).mono (Set.subset_univ _)) (hfin.prod (Finset.finite_toSet _))
    rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range] at hle
    exact hle
  have hbot : {b | 𝔄.Bottommost b}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr
      fun b hb b' hb' => 𝔄.le₂_linear.antisymm _ _ (hb b') (hb' b)
  have htop : {b | 𝔄.Topmost b}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr
      fun b hb b' hb' => 𝔄.le₂_linear.antisymm _ _ (hb' b) (hb b')
  have hsub : court 𝔄 ⊆ (({b | rank 𝔄 true b < m + 2} ∪ {b | rank 𝔄 false b < m + 2}) ∪
      {b | 𝔄.Bottommost b}) ∪ {b | 𝔄.Topmost b} := by
    rintro b (⟨s, α, hb⟩ | hb | hb)
    · cases s
      · exact Or.inl (Or.inl (Or.inr hb.2))
      · exact Or.inl (Or.inl (Or.inl hb.2))
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hb
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le (({b | rank 𝔄 true b < m + 2} ∪
    {b | rank 𝔄 false b < m + 2}) ∪ {b | 𝔄.Bottommost b}) {b | 𝔄.Topmost b}
  have h3 := Set.ncard_union_le ({b | rank 𝔄 true b < m + 2} ∪
    {b | rank 𝔄 false b < m + 2}) {b | 𝔄.Bottommost b}
  have h4 := Set.ncard_union_le {b | rank 𝔄 true b < m + 2} {b | rank 𝔄 false b < m + 2}
  have h5 := hE true
  have h6 := hE false
  have h7 : 2 * (m + 2) * N₁ (scott χ χs) =
      N₁ (scott χ χs) * (m + 2) + N₁ (scott χ χs) * (m + 2) := by ring
  omega

/-- Paper: "Every element demands at most $m$ different witnesses, hence
$|\rmW_{i+1}| \leqslant m|\rmW_i|$"

The witnesses of the elements of a set `X` (those outside a set `Y`) are at most `m · |X|`.

Paper uses: none -/
theorem Confine.step2 [Finite A] (𝔄 : Model χ χs A) (X Y : Set A) :
    {w | w ∉ Y ∧ ∃ b ∈ X, ∃ i, w = 𝔄.wit b i}.ncard ≤ m * X.ncard := by
  have hsub : {w | w ∉ Y ∧ ∃ b ∈ X, ∃ i, w = 𝔄.wit b i} ⊆
      (fun p : A × Fin m => 𝔄.wit p.1 p.2) '' (X ×ˢ (Set.univ : Set (Fin m))) := by
    rintro w ⟨_, b, hb, i, rfl⟩
    exact ⟨(b, i), ⟨hb, Set.mem_univ i⟩, rfl⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ((fun p : A × Fin m => 𝔄.wit p.1 p.2) ''
      (X ×ˢ (Set.univ : Set (Fin m)))).ncard ≤ (X ×ˢ (Set.univ : Set (Fin m))).ncard :=
    Set.ncard_image_le (Set.toFinite _)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin] at h2
  rw [Nat.mul_comm]
  exact h1.trans h2

/-- Paper: "and $|\rmW| \leqslant (1{+}m{+}m^2)|\Wz|$"

Paper uses: none -/
theorem Confine.step3 (𝔄 : Model χ χs A)
    (hW₁ : (W₁ 𝔄).ncard ≤ m * (court 𝔄).ncard) (hW₂ : (W₂ 𝔄).ncard ≤ m * (W₁ 𝔄).ncard) :
    (W 𝔄).ncard ≤ (1 + m + m ^ 2) * (court 𝔄).ncard := by
  have h1 := Set.ncard_union_le (court 𝔄 ∪ W₁ 𝔄) (W₂ 𝔄)
  have h2 := Set.ncard_union_le (court 𝔄) (W₁ 𝔄)
  have h3 : (W₂ 𝔄).ncard ≤ m * (m * (court 𝔄).ncard) :=
    hW₂.trans (Nat.mul_le_mul_left m hW₁)
  have h4 : (1 + m + m ^ 2) * (court 𝔄).ncard =
      (court 𝔄).ncard + m * (court 𝔄).ncard + m * (m * (court 𝔄).ncard) := by ring
  rw [h4]
  show (court 𝔄 ∪ W₁ 𝔄 ∪ W₂ 𝔄).ncard ≤ _
  omega

/-- Paper: "$= O(|\varphi|^3 \rmN_1)$."

The paper states this without proof.
The evident argument: with `m ≤ |φ|` and `N₁ ≥ 1` (a `1`-type is realised in `𝔄`), the bound
`(1 + m + m²)(2(m + 2)N₁ + 2)` on `|W|` is at most `24 · |φ|³ · N₁`.

Paper uses: none -/
theorem Confine.step4 [Finite A] [Nonempty A] (𝔄 : Model χ χs A)
    (hfin : (oneTypes O (scott χ χs)).Finite) :
    (1 + m + m ^ 2) * (2 * (m + 2) * N₁ (scott χ χs) + 2) ≤
      24 * (scott χ χs).size ^ 3 * N₁ (scott χ χs) := by
  have hm : m ≤ (scott χ χs).size := conjuncts_le_size χ χs
  have hpos : 1 ≤ (scott χ χs).size := by
    simp only [scott, Formula.size]
    omega
  have hN : 1 ≤ N₁ (scott χ χs) := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (Set.ncard_pos hfin).mpr
      ⟨tp 𝔄 a, A, inferInstance, inferInstance, 𝔄.str, a, 𝔄.ordered, rfl⟩
  have h1 : 1 + m + m ^ 2 ≤ 3 * (scott χ χs).size ^ 2 := by nlinarith
  have h2 : 2 * (m + 2) * N₁ (scott χ χs) + 2 ≤
      8 * ((scott χ χs).size * N₁ (scott χ χs)) := by nlinarith
  calc (1 + m + m ^ 2) * (2 * (m + 2) * N₁ (scott χ χs) + 2)
      ≤ 3 * (scott χ χs).size ^ 2 * (8 * ((scott χ χs).size * N₁ (scott χ χs))) :=
        Nat.mul_le_mul h1 h2
    _ = 24 * (scott χ χs).size ^ 3 * N₁ (scott χ χs) := by ring

/-- Paper: "Each remaining $\tp{\strA}{\ela,\elw_i}$ determines the $1$-type of~$\elw_i$ and
the $\lesseq_1$-side of~$\ela$ on which it lies; we split the indices into classes according
to this~pair."

Paper uses: none -/
theorem Confine.step5 (𝔄 : Model χ χs A) (a : A) (i : Fin m) (hi : 𝔄.RemoteWitness a i) :
    i ∈ cls 𝔄 a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i)) := by
  refine ⟨hi, rfl, ?_⟩
  by_cases h : Beyond 𝔄 true a (𝔄.wit a i)
  · have hs : sideOf 𝔄 a (𝔄.wit a i) = true := by simp [sideOf, h]
    rw [hs]
    exact h
  · have hs : sideOf 𝔄 a (𝔄.wit a i) = false := by simp [sideOf, h]
    rw [hs]
    exact (beyond_total 𝔄 true hi.1).resolve_left h

/-- Paper: "If $\alpha$ has fewer than $2m{+}4$ realisations, all of them lie in~$\Wz$,"

Paper uses: none -/
theorem Confine.step6 [Finite A] (𝔄 : Model χ χs A) (α : Set (Atom ν κ))
    (hfew : {b | tp 𝔄 b = α}.ncard < 2 * m + 4) :
    ∀ b, tp 𝔄 b = α → b ∈ court 𝔄 := by
  intro b hb
  have hcount := count_eq 𝔄 b
  rw [hb] at hcount
  have hrank : rank 𝔄 true b < m + 2 ∨ rank 𝔄 false b < m + 2 := by omega
  rcases hrank with h | h
  · exact Or.inl ⟨true, α, hb, h⟩
  · exact Or.inl ⟨false, α, hb, h⟩

/-- Paper: "for $i \in \rmJ$ there are two cases: either $\elw_i \in \Rtype$, or $\elw_i$ lies
strictly to the left of all of~$\Rtype$ and then every element of~$\Rtype$ lies to the right
of~$\ela$~as~well."

Paper uses: none -/
theorem Confine.step7 [Finite A] (𝔄 : Model χ χs A) (a : A) (s : Bool) (α : Set (Atom ν κ))
    (i : Fin m) (hi : i ∈ cls 𝔄 a s α) :
    𝔄.wit a i ∈ extreme 𝔄 s α ∨
      ((∀ v ∈ extreme 𝔄 s α, Beyond 𝔄 s (𝔄.wit a i) v) ∧
        ∀ v ∈ extreme 𝔄 s α, Beyond 𝔄 s a v) := by
  by_cases hw : 𝔄.wit a i ∈ extreme 𝔄 s α
  · exact Or.inl hw
  · have hbeyond : ∀ v ∈ extreme 𝔄 s α, Beyond 𝔄 s (𝔄.wit a i) v := by
      intro v hv
      have hne : 𝔄.wit a i ≠ v := fun h => hw (h ▸ hv)
      refine (beyond_total 𝔄 s hne).resolve_right fun h => hw ⟨hi.2.1, ?_⟩
      exact (rank_lt 𝔄 (hv.1.trans hi.2.1.symm) h).trans hv.2
    exact Or.inr ⟨hbeyond, fun v hv => beyond_trans 𝔄 hi.2.2 (hbeyond v hv)⟩

/-- Paper: "and at least $m$ of its elements are remote from~$\ela$,"

Here `α` has at least `2m + 4` realisations, so that `R_α` has `m + 2` elements, and `a` lies
outside the court.

Paper uses: none -/
theorem Confine.step8 [Finite A] (𝔄 : Model χ χs A) (a : A) (s : Bool) (α : Set (Atom ν κ))
    (hmany : ¬ {b | tp 𝔄 b = α}.ncard < 2 * m + 4) (ha : a ∉ court 𝔄) :
    m ≤ {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}.ncard := by
  have hcard : m + 2 ≤ (extreme 𝔄 s α).ncard := extreme_card 𝔄 s α (by omega)
  have hsub : extreme 𝔄 s α ⊆
      {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v} ∪ {v | Close O 𝔄.str a v} := by
    intro v hv
    by_cases hc : Close O 𝔄.str a v
    · exact Or.inr hc
    · exact Or.inl ⟨hv, fun h => ha (Or.inl ⟨s, α, h ▸ hv⟩), hc⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}
    {v | Close O 𝔄.str a v}
  have h3 := close_card 𝔄 a
  omega

/-- Paper: "while the set $\set{\elw_i \mid i \in \rmJ}$ has at most $|\rmJ| \leqslant m$
elements."

Paper uses: none -/
theorem Confine.step9 (𝔄 : Model χ χs A) (a : A) (s : Bool) (α : Set (Atom ν κ)) :
    (𝔄.wit a '' cls 𝔄 a s α).ncard ≤ m := by
  have h1 : (𝔄.wit a '' cls 𝔄 a s α).ncard ≤ (cls 𝔄 a s α).ncard :=
    Set.ncard_image_le (Set.toFinite _)
  have h2 : (cls 𝔄 a s α).ncard ≤ Nat.card (Fin m) := Set.ncard_le_card _
  rw [Nat.card_fin] at h2
  exact h1.trans h2

/-- Paper: "So we may pick an injection $\elw \mapsto \elv_{\elw}$ of this set into the
elements of~$\Rtype$ remote from~$\ela$ that fixes every $\elw \in \Rtype$,"

Paper uses: none -/
theorem Confine.step10 [Finite A] (𝔄 : Model χ χs A) (a : A) (s : Bool) (α : Set (Atom ν κ))
    (hrem : m ≤ {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}.ncard)
    (hJ : (𝔄.wit a '' cls 𝔄 a s α).ncard ≤ m) :
    ∃ f : A → A, Set.InjOn f (𝔄.wit a '' cls 𝔄 a s α) ∧
      (∀ i ∈ cls 𝔄 a s α,
        f (𝔄.wit a i) ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a (f (𝔄.wit a i))) ∧
      ∀ i ∈ cls 𝔄 a s α, 𝔄.wit a i ∈ extreme 𝔄 s α → f (𝔄.wit a i) = 𝔄.wit a i := by
  classical
  have : Nonempty A := ⟨a⟩
  have hle : (𝔄.wit a '' cls 𝔄 a s α).ncard ≤
      {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}.ncard := hJ.trans hrem
  have hdiff := (Set.ncard_le_ncard_iff_ncard_sdiff_le_ncard_sdiff (Set.toFinite _)
    (Set.toFinite _)).mp hle
  have hfinS : (𝔄.wit a '' cls 𝔄 a s α \
      {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}).Finite := Set.toFinite _
  have hfinT : ({v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v} \
      𝔄.wit a '' cls 𝔄 a s α).Finite := Set.toFinite _
  obtain ⟨g, hg, hginj⟩ := hfinS.exists_injOn_of_encard_le
    (t := {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v} \ 𝔄.wit a '' cls 𝔄 a s α)
    (by rw [← hfinS.cast_ncard_eq, ← hfinT.cast_ncard_eq]; exact_mod_cast hdiff)
  refine ⟨fun w => if w ∈ {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v} then w else g w,
    ?_, ?_, ?_⟩
  · rintro w hw w' hw' h
    by_cases h₁ : w ∈ {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v} <;>
      by_cases h₂ : w' ∈ {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}
    · simpa only [if_pos h₁, if_pos h₂] using h
    · simp only [if_pos h₁, if_neg h₂] at h
      exact absurd hw (h ▸ (hg ⟨hw', h₂⟩).2)
    · simp only [if_neg h₁, if_pos h₂] at h
      exact absurd hw' (h ▸ (hg ⟨hw, h₁⟩).2)
    · simp only [if_neg h₁, if_neg h₂] at h
      exact hginj ⟨hw, h₁⟩ ⟨hw', h₂⟩ h
  · intro i hi
    by_cases h₁ : 𝔄.wit a i ∈ {v | v ∈ extreme 𝔄 s α ∧ Remote O 𝔄.str a v}
    · simp only [if_pos h₁]
      exact h₁
    · simp only [if_neg h₁]
      exact (hg ⟨⟨i, hi, rfl⟩, h₁⟩).1
  · intro i hi hw
    exact if_pos ⟨hw, hi.1⟩

/-- Paper: "This is legitimate: the old and the new $2$-type agree on the $1$-types of both
arguments, both place $\vary$ to the right of~$\varx$, and neither contains an
$\pS_2$-atom."

For a pair `(a, c)` whose `2`-type is imposed from the pair `(a, w)`: `c` and `w` have the
same `1`-type, lie on the same side of `a`, and both are remote from `a`.

Paper uses: none -/
theorem Confine.step11 (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (hf : ∀ a, a ∉ court 𝔄 ∪ W₁ 𝔄 → ∀ s α, ClassMap 𝔄 a s α (f a s α))
    (hsplit : ∀ a i, 𝔄.RemoteWitness a i →
      i ∈ cls 𝔄 a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i))) :
    ∀ a c, src 𝔄 f a c ≠ c →
      tp 𝔄 c = tp 𝔄 (src 𝔄 f a c) ∧
      (∃ s, Beyond 𝔄 s a c ∧ Beyond 𝔄 s a (src 𝔄 f a c)) ∧
      Remote O 𝔄.str a c ∧ Remote O 𝔄.str a (src 𝔄 f a c) := by
  intro a c h
  obtain ⟨j, ha, hj, hc, hs⟩ := src_spec 𝔄 f h
  obtain ⟨_, hr, ht, hb⟩ := newWit_class 𝔄 f hf hsplit ha hj
  rw [hs, hc]
  exact ⟨ht, ⟨_, hb, (hsplit a j hj).2.2⟩, hr, hj⟩

/-- Paper: "So $\lesseq_1$, $\lesseq_2$, $\pS_2$ and all $1$-types survive,"

Paper uses: none -/
theorem Confine.step12 (hnf : IsNormalForm O χ χs) (𝔄 : Model χ χs A)
    (f : A → Bool → Set (Atom ν κ) → A → A)
    (hlegit : ∀ a c, src 𝔄 f a c ≠ c →
      tp 𝔄 c = tp 𝔄 (src 𝔄 f a c) ∧
      (∃ s, Beyond 𝔄 s a c ∧ Beyond 𝔄 s a (src 𝔄 f a c)) ∧
      Remote O 𝔄.str a c ∧ Remote O 𝔄.str a (src 𝔄 f a c)) :
    ∀ a, tp1 O (scott χ χs) 𝔄.str a = tp1 O (scott χ χs) (rebound 𝔄 f) a := by
  have hirr : ∀ a, src 𝔄 f a a = a := fun a =>
    Classical.not_not.mp fun h => (hlegit a a h).2.2.1.1 rfl
  intro a
  ext α
  refine and_congr_right fun hα => ?_
  cases α with
  | eq s t =>
    show 𝔄.str.val (asg a a) s = 𝔄.str.val (asg a a) t ↔
      (rebound 𝔄 f).val (asg a a) s = (rebound 𝔄 f).val (asg a a) t
    rw [val_rebound, val_rebound]
  | ord o s t =>
    show 𝔄.str.ord o (𝔄.str.val (asg a a) s) (𝔄.str.val (asg a a) t) ↔
      𝔄.str.ord o ((rebound 𝔄 f).val (asg a a) s) ((rebound 𝔄 f).val (asg a a) t)
    rw [val_rebound, val_rebound]
  | rel P ts =>
    have hmap : ∀ 𝔅 : Struct ν κ A,
        ts.map (𝔅.val (asg a a)) = List.replicate ts.length a := by
      intro 𝔅
      refine List.eq_replicate_iff.mpr ⟨List.length_map _, ?_⟩
      intro b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      obtain ⟨v, rfl⟩ := term_var hnf hα (t := t) ht
      cases v <;> rfl
    show 𝔄.str.rel P (ts.map (𝔄.str.val (asg a a))) ↔
      (rebound 𝔄 f).rel P (ts.map ((rebound 𝔄 f).val (asg a a)))
    rw [hmap, hmap]
    exact (rebound_rel_replicate 𝔄 f P (hirr a) ts.length).symm

/-- Paper: "and the imposed $2$-type is realised in~$\strA$ and hence entails~$\chi$."

Every type realised in the model `𝔄` entails `χ`: condition (ii) of the three conditions.
The sentence cites no result; that it rests on the three conditions is how it is read here.

Paper uses: Lax238815.ThreeConditions.three_conditions -/
theorem Confine.step13 [Finite A] [Nonempty A] (hnf : IsNormalForm O χ χs)
    (𝔄 : Model χ χs A) : TypesEntail 𝔄.str χ := by
  exact ((three_conditions O χ χs hnf 𝔄.str).mp ⟨𝔄.ordered, 𝔄.models⟩).2.1

/-- Paper: "Every pair touched above has one endpoint outside $\Wz \cup \Wo$ and the other
inside~$\Wz$."

Paper uses: none -/
theorem Confine.step14 (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (hf : ∀ a, a ∉ court 𝔄 ∪ W₁ 𝔄 → ∀ s α, ClassMap 𝔄 a s α (f a s α))
    (hsplit : ∀ a i, 𝔄.RemoteWitness a i →
      i ∈ cls 𝔄 a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i))) :
    ∀ a c, src 𝔄 f a c ≠ c → a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ c ∈ court 𝔄 := by
  intro a c h
  obtain ⟨j, ha, hj, hc, _⟩ := src_spec 𝔄 f h
  rw [hc]
  exact ⟨ha, (newWit_class 𝔄 f hf hsplit ha hj).1⟩

/-- Not in the paper: that the redefinition gives every pair `(b, c)` of `𝔅` the `2`-type
that was imposed on it, or its own `2`-type in `𝔄` if the pair is untouched, is taken for
granted; it holds since a pair is touched from one endpoint only, and legitimately.

Paper uses: none -/
theorem Confine.tp2_rebound (hnf : IsNormalForm O χ χs) (𝔄 : Model χ χs A)
    (f : A → Bool → Set (Atom ν κ) → A → A)
    (hlegit : ∀ a c, src 𝔄 f a c ≠ c →
      tp 𝔄 c = tp 𝔄 (src 𝔄 f a c) ∧
      (∃ s, Beyond 𝔄 s a c ∧ Beyond 𝔄 s a (src 𝔄 f a c)) ∧
      Remote O 𝔄.str a c ∧ Remote O 𝔄.str a (src 𝔄 f a c))
    (htouched : ∀ a c, src 𝔄 f a c ≠ c → a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ c ∈ court 𝔄) :
    ∀ b c, tp2 O (scott χ χs) (rebound 𝔄 f) b c =
      tp2 O (scott χ χs) 𝔄.str (src 𝔄 f c b) (src 𝔄 f b c) := by
  classical
  have hirr : ∀ a, src 𝔄 f a a = a := fun a =>
    Classical.not_not.mp fun h => (hlegit a a h).2.2.1.1 rfl
  intro b c
  have hg : ∀ v, asg b c v = b ∨ asg b c v = c := by
    intro v
    cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hg' : ∀ v, asg b c v = c ∨ asg b c v = b := fun v => (hg v).symm
  ext α
  refine and_congr_right fun hα => ?_
  by_cases hbc : src 𝔄 f b c = c
  · by_cases hcb : src 𝔄 f c b = b
    · rw [hbc, hcb]
      exact holdsAtom_rebound hnf 𝔄 f (p := b) (q := c) (w := c) id rfl rfl hbc hcb
        (hirr b) (hirr c) rfl (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) Iff.rfl (asg b c) hg α hα
    · obtain ⟨ht, ⟨s, hs₁, hs₂⟩, hr₁, hr₂⟩ := hlegit c b hcb
      have hfun : (fun z => if z = b then src 𝔄 f c b else z) ∘ asg b c =
          asg (src 𝔄 f c b) (src 𝔄 f b c) := by
        funext v
        cases v
        · exact if_pos rfl
        · exact (if_neg hr₁.1).trans hbc.symm
      rw [← hfun]
      exact holdsAtom_rebound hnf 𝔄 f (p := c) (q := b) (w := src 𝔄 f c b)
        (fun z => if z = b then src 𝔄 f c b else z) (if_neg hr₁.1) (if_pos rfl) rfl hbc
        (hirr c) (hirr b) ht (ord_iff 𝔄 hs₁ hs₂ hr₁ hr₂) (iff_of_false hr₁.1 hr₂.1)
        (asg b c) hg' α hα
  · have hcb : src 𝔄 f c b = b :=
      Classical.not_not.mp fun h => (htouched c b h).1 (Or.inl (htouched b c hbc).2)
    obtain ⟨ht, ⟨s, hs₁, hs₂⟩, hr₁, hr₂⟩ := hlegit b c hbc
    have hfun : (fun z => if z = c then src 𝔄 f b c else z) ∘ asg b c =
        asg (src 𝔄 f c b) (src 𝔄 f b c) := by
      funext v
      cases v
      · exact (if_neg hr₁.1).trans hcb.symm
      · exact if_pos rfl
    rw [← hfun]
    exact holdsAtom_rebound hnf 𝔄 f (p := b) (q := c) (w := src 𝔄 f b c)
      (fun z => if z = c then src 𝔄 f b c else z) (if_neg hr₁.1) (if_pos rfl) rfl hcb
      (hirr b) (hirr c) ht (ord_iff 𝔄 hs₁ hs₂ hr₁ hr₂) (iff_of_false hr₁.1 hr₂.1)
      (asg b c) hg α hα

/-- Not in the paper: the paper identifies a type with the conjunction of its literals, so
that a `2`-type decides the conjuncts `χ` and `χᵢ` of the sentence; here, pairs with the same
`2`-type satisfy the same conjuncts.

Paper uses: none -/
theorem Confine.sat_of_tp2 (hnf : IsNormalForm O χ χs) (𝔄 𝔅 : Struct ν κ A)
    (ψ : Formula ν κ) (hψ : ψ = χ ∨ ∃ i, ψ = χs i) (a b a' b' : A)
    (h : tp2 O (scott χ χs) 𝔅 a b = tp2 O (scott χ χs) 𝔄 a' b') :
    𝔅.Sat (asg a b) ψ ↔ 𝔄.Sat (asg a' b') ψ := by
  have hqf : ψ.QuantifierFree := by
    rcases hψ with rfl | ⟨i, rfl⟩
    · exact hnf.1
    · exact hnf.2.1 i
  refine FormulaFacts.qf_sat_congr 𝔅 𝔄 (asg a b) (asg a' b') ψ hqf fun α hα => ?_
  have hsig : α ∈ sigAtoms O (scott χ χs) Set.univ :=
    FormulaFacts.atom_in_sig hnf.2.2.1.1.2 (atoms_conjunct χ χs hψ hα)
  have hmem := Set.ext_iff.mp h α
  exact ⟨fun h₁ => (hmem.mp ⟨hsig, h₁⟩).2, fun h₁ => (hmem.mpr ⟨hsig, h₁⟩).2⟩

/-- Paper: "Its remote witnesses now lie in~$\Wz$ and still witness their demands."

The new witness for an index whose old witness is remote lies in the court, is remote from
`a`, and its pair with `a` carries the `2`-type of the pair of `a` and the old witness.
The hypothesis `hinj` is the next sentence of the paper, which the paper gives as the reason.

Paper uses: none -/
theorem Confine.step15 (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (hf : ∀ a, a ∉ court 𝔄 ∪ W₁ 𝔄 → ∀ s α, ClassMap 𝔄 a s α (f a s α))
    (hsplit : ∀ a i, 𝔄.RemoteWitness a i →
      i ∈ cls 𝔄 a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i)))
    (a : A) (ha : a ∉ court 𝔄 ∪ W₁ 𝔄)
    (hinj : ∀ i j, 𝔄.RemoteWitness a i → 𝔄.RemoteWitness a j →
      newWit 𝔄 f a i = newWit 𝔄 f a j → 𝔄.wit a i = 𝔄.wit a j)
    (i : Fin m) (hi : 𝔄.RemoteWitness a i) :
    newWit 𝔄 f a i ∈ court 𝔄 ∧ Remote O 𝔄.str a (newWit 𝔄 f a i) ∧
      src 𝔄 f a (newWit 𝔄 f a i) = 𝔄.wit a i := by
  classical
  obtain ⟨hc, hr, _, _⟩ := newWit_class 𝔄 f hf hsplit ha hi
  refine ⟨hc, hr, ?_⟩
  have hex : ∃ i', (a ∉ court 𝔄 ∪ W₁ 𝔄 ∧ 𝔄.RemoteWitness a i') ∧
      newWit 𝔄 f a i = newWit 𝔄 f a i' := ⟨i, ⟨ha, hi⟩, rfl⟩
  have hs : src 𝔄 f a (newWit 𝔄 f a i) = 𝔄.wit a (Classical.choose hex) := dif_pos hex
  obtain ⟨⟨_, h₂⟩, h₃⟩ := Classical.choose_spec hex
  rw [hs]
  exact (hinj i _ hi h₂ h₃).symm

/-- Paper: "Indeed, distinct witnesses of one class get distinct targets, and distinct
classes pick targets from disjoint sets: these belong to distinct $1$-types, or, for
one~$\alpha$ with at least $2m{+}4$ realisations, one set consists of the $m{+}2$ leftmost
and the other of the $m{+}2$ rightmost~ones."

Not in the paper: a class that is left alone counts here with its own witnesses as targets.
If `α` has at least `2m + 4` realisations, these witnesses are among the `m + 2` leftmost or
the `m + 2` rightmost ones, and the paper's reason applies. If `α` has fewer, both classes of
`a` of `1`-type `α` are left alone, and equal targets are then equal witnesses.

Paper uses: none -/
theorem Confine.step16 [Finite A] (𝔄 : Model χ χs A) (f : A → Bool → Set (Atom ν κ) → A → A)
    (hf : ∀ a, a ∉ court 𝔄 ∪ W₁ 𝔄 → ∀ s α, ClassMap 𝔄 a s α (f a s α))
    (hsplit : ∀ a i, 𝔄.RemoteWitness a i →
      i ∈ cls 𝔄 a (sideOf 𝔄 a (𝔄.wit a i)) (tp 𝔄 (𝔄.wit a i)))
    (a : A) (ha : a ∉ court 𝔄 ∪ W₁ 𝔄) :
    ∀ i j, 𝔄.RemoteWitness a i → 𝔄.RemoteWitness a j →
      newWit 𝔄 f a i = newWit 𝔄 f a j → 𝔄.wit a i = 𝔄.wit a j := by
  intro i j hi hj heq
  obtain ⟨_, _, hti, _⟩ := newWit_class 𝔄 f hf hsplit ha hi
  obtain ⟨_, _, htj, _⟩ := newWit_class 𝔄 f hf hsplit ha hj
  have hα : tp 𝔄 (𝔄.wit a i) = tp 𝔄 (𝔄.wit a j) :=
    hti.symm.trans ((congrArg (tp 𝔄) heq).trans htj)
  have hci := hsplit a i hi
  have hcj := hsplit a j hj
  rw [newWit_pos 𝔄 f ha hi, newWit_pos 𝔄 f ha hj] at heq
  generalize sideOf 𝔄 a (𝔄.wit a i) = si at hci heq
  generalize sideOf 𝔄 a (𝔄.wit a j) = sj at hcj heq
  rw [hα] at hci heq
  by_cases hs : si = sj
  · subst hs
    exact (hf a ha si _).1 ⟨i, hci, rfl⟩ ⟨j, hcj, rfl⟩ heq
  · by_cases hfew : {b | tp 𝔄 b = tp 𝔄 (𝔄.wit a j)}.ncard < 2 * m + 4
    · have h₁ := ((hf a ha si _).2.2.1 i hci).1 hfew
      have h₂ := ((hf a ha sj _).2.2.1 j hcj).1 hfew
      rw [h₁, h₂] at heq
      exact heq
    · have h₁ := ((hf a ha si _).2.2.1 i hci).2 hfew
      have h₂ := ((hf a ha sj _).2.2.1 j hcj).2 hfew
      rw [heq] at h₁
      exfalso
      have hcount := count_eq 𝔄 (f a sj (tp 𝔄 (𝔄.wit a j)) (𝔄.wit a j))
      rw [h₂.1] at hcount
      have hr₁ := h₁.2
      have hr₂ := h₂.2
      cases si <;> cases sj <;> first | exact hs rfl | omega

/-- Not in the paper: that the three conditions checked in the proof make `𝔅` a model of the
sentence is left unsaid; it is the observation on models of sentences in Scott normal form.

Paper uses: Lax238815.ThreeConditions.three_conditions -/
theorem Confine.models_of_conditions [Finite A] [Nonempty A] (hnf : IsNormalForm O χ χs)
    (𝔅 : Struct ν κ A) (hord : Ordered O 𝔅) (hχ : TypesEntail 𝔅 χ)
    (hwit : ∀ a, ∃ w : Fin m → A, Witnesses 𝔅 χs a w) : 𝔅.Models (scott χ χs) := by
  exact ((three_conditions O χ χs hnf 𝔅).mpr ⟨hord, hχ, hwit⟩).2

/--
---
conclusion: Lax238815.Confine.confine
assumptions:
  - Lax238815.ThreeConditions.three_conditions
  - Lax238815.TypeCount.type_count
---
The royal court `W₀` is closed under witnesses twice, which gives `W = W₀ ∪ W₁ ∪ W₂` of size
`O(|φ|³ · N₁)`. Every element outside `W₀ ∪ W₁` has its remote witnesses rebound, class by
class, to court elements of the same `1`-type and on the same side that are remote from it;
the rebound pairs take over the old `2`-types, and no witness is lost.
-/
theorem Confine : ∃ c : ℕ, ∀ {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ),
    IsNormalForm O χ χs →
    ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A),
    ∃ (𝔅 : Model χ χs A) (W : Set A),
      W.ncard ≤ c * (scott χ χs).size ^ 3 * N₁ (scott χ χs) ∧
      (∀ b, 𝔅.Bottommost b → b ∈ W) ∧ (∀ b, 𝔅.Topmost b → b ∈ W) ∧
      (∀ a i, 𝔅.RemoteWitness a i → 𝔅.wit a i ∈ W) ∧
      (∀ a, tp1 O (scott χ χs) 𝔄.str a = tp1 O (scott χ χs) 𝔅.str a) ∧
      𝔄.str.ord (.le 1) = 𝔅.str.ord (.le 1) ∧ 𝔄.le₂ = 𝔅.le₂ ∧
      𝔄.str.ord (.succ 2) = 𝔅.str.ord (.succ 2) := by
  -- not in the paper: the constant of `O(·)` is fixed before the sentence
  refine ⟨24, ?_⟩
  intro ν κ m χ χs hnf A _ _ 𝔄
  -- paper: "We assemble the desired set W = W₀ ⊍ W₁ ⊍ W₂ in two stages, rewire connections
  -- of the elements outside W₀ ∪ W₁, and finally check that no witness was lost on the way."
  -- not in the paper: the set of `1`-types, whose size is `N₁`, is finite
  have hfin : (oneTypes O (scott χ χs)).Finite := Confine.oneTypes_finite hnf
  -- paper: "For each 1-type α realised in 𝔄, the court W₀ collects the m+2 leftmost and the
  -- m+2 rightmost realisations of α, or all of them if there are fewer than 2m+4. It also
  -- contains the bottommost and the topmost element of A, so that |W₀| ≤ 2(m+2)N₁ + 2."
  have hbot : ∀ b, 𝔄.Bottommost b → b ∈ Confine.court 𝔄 := fun _ hb => Or.inr (Or.inl hb)
  have htop : ∀ b, 𝔄.Topmost b → b ∈ Confine.court 𝔄 := fun _ hb => Or.inr (Or.inr hb)
  have hW₀ : (Confine.court 𝔄).ncard ≤ 2 * (m + 2) * N₁ (scott χ χs) + 2 :=
    Confine.step1 𝔄 hfin
  -- paper: "Let the set W₁ hold the witnesses of the elements of W₀ that lie outside W₀, and
  -- let W₂ do the same for W₁ outside W₀ ⊍ W₁. Put W := W₀ ⊍ W₁ ⊍ W₂. Every element demands
  -- at most m different witnesses, hence |W_{i+1}| ≤ m|W_i|"
  have hW₁ : (Confine.W₁ 𝔄).ncard ≤ m * (Confine.court 𝔄).ncard :=
    Confine.step2 𝔄 (Confine.court 𝔄) (Confine.court 𝔄)
  have hW₂ : (Confine.W₂ 𝔄).ncard ≤ m * (Confine.W₁ 𝔄).ncard :=
    Confine.step2 𝔄 (Confine.W₁ 𝔄) (Confine.court 𝔄 ∪ Confine.W₁ 𝔄)
  -- paper: "and |W| ≤ (1+m+m²)|W₀| = O(|φ|³ N₁)."
  have hW : (Confine.W 𝔄).ncard ≤ (1 + m + m ^ 2) * (Confine.court 𝔄).ncard :=
    Confine.step3 𝔄 hW₁ hW₂
  have hO : (1 + m + m ^ 2) * (2 * (m + 2) * N₁ (scott χ χs) + 2) ≤
      24 * (scott χ χs).size ^ 3 * N₁ (scott χ χs) := Confine.step4 𝔄 hfin
  -- paper: "The structure 𝔅 differs from 𝔄 only in the 2-types and witnesses that we now
  -- redefine, for all a ∈ A ∖ (W₀ ∪ W₁) at once. Fix such an a, write w_i for its witness for
  -- χ_i, and discard those i for which w_i is close to a. Each remaining tp(a, w_i)
  -- determines the 1-type of w_i and the ⪯₁-side of a on which it lies; we split the indices
  -- into classes according to this pair."
  have hsplit : ∀ a i, 𝔄.RemoteWitness a i →
      i ∈ Confine.cls 𝔄 a (Confine.sideOf 𝔄 a (𝔄.wit a i)) (Confine.tp 𝔄 (𝔄.wit a i)) :=
    fun a i hi => Confine.step5 𝔄 a i hi
  -- paper: "Consider such a class J, say of 1-type α and to the right of a."
  -- not in the paper: the classes to the left of `a` are treated in the same way; the side
  -- is the parameter `s`
  have hclass : ∀ a, a ∉ Confine.court 𝔄 ∪ Confine.W₁ 𝔄 → ∀ (s : Bool) (α : Set (Atom ν κ)),
      ∃ f : A → A, Confine.ClassMap 𝔄 a s α f := by
    intro a ha s α
    by_cases hfew : {b | Confine.tp 𝔄 b = α}.ncard < 2 * m + 4
    · -- paper: "If α has fewer than 2m+4 realisations, all of them lie in W₀, the w_i with
      -- i ∈ J included, and we leave J alone."
      have hall : ∀ b, Confine.tp 𝔄 b = α → b ∈ Confine.court 𝔄 := Confine.step6 𝔄 α hfew
      exact ⟨id, Set.injOn_id _, fun i hi => ⟨hall _ hi.2.1, hi.1, hi.2.1, hi.2.2⟩,
        fun i _ => ⟨fun _ => rfl, fun h => absurd hfew h⟩, fun i _ _ => rfl⟩
    · -- paper: "Otherwise the m+2 rightmost realisations of α form a set R_α ⊆ W₀, and for
      -- i ∈ J there are two cases: either w_i ∈ R_α, or w_i lies strictly to the left of all
      -- of R_α and then every element of R_α lies to the right of a as well."
      have hR : Confine.extreme 𝔄 s α ⊆ Confine.court 𝔄 := fun _ hb => Or.inl ⟨s, α, hb⟩
      have hcases : ∀ i ∈ Confine.cls 𝔄 a s α, 𝔄.wit a i ∈ Confine.extreme 𝔄 s α ∨
          ((∀ v ∈ Confine.extreme 𝔄 s α, Confine.Beyond 𝔄 s (𝔄.wit a i) v) ∧
            ∀ v ∈ Confine.extreme 𝔄 s α, Confine.Beyond 𝔄 s a v) :=
        fun i hi => Confine.step7 𝔄 a s α i hi
      by_cases hfirst : ∀ i ∈ Confine.cls 𝔄 a s α, 𝔄.wit a i ∈ Confine.extreme 𝔄 s α
      · -- paper: "If the first case holds for all i ∈ J, we leave J alone."
        exact ⟨id, Set.injOn_id _,
          fun i hi => ⟨hR (hfirst i hi), hi.1, hi.2.1, hi.2.2⟩,
          fun i hi => ⟨fun _ => rfl, fun _ => hfirst i hi⟩, fun i _ _ => rfl⟩
      · -- paper: "Otherwise all of R_α lies to the right of a, and at least m of its elements
        -- are remote from a, while the set {w_i | i ∈ J} has at most |J| ≤ m elements."
        have hright : ∀ v ∈ Confine.extreme 𝔄 s α, Confine.Beyond 𝔄 s a v := by
          obtain ⟨i, hi, hni⟩ := not_forall₂.mp hfirst
          exact ((hcases i hi).resolve_left hni).2
        have hrem : m ≤ {v | v ∈ Confine.extreme 𝔄 s α ∧ Remote O 𝔄.str a v}.ncard :=
          Confine.step8 𝔄 a s α hfew (fun h => ha (Or.inl h))
        have hJ : (𝔄.wit a '' Confine.cls 𝔄 a s α).ncard ≤ m := Confine.step9 𝔄 a s α
        -- paper: "So we may pick an injection w ↦ v_w of this set into the elements of R_α
        -- remote from a that fixes every w ∈ R_α,"
        obtain ⟨g, hinj, hmaps, hfix⟩ := Confine.step10 𝔄 a s α hrem hJ
        exact ⟨g, hinj,
          fun i hi => ⟨hR (hmaps i hi).1, (hmaps i hi).2, (hmaps i hi).1.1,
            hright _ (hmaps i hi).1⟩,
          fun i hi => ⟨fun h => absurd h hfew, fun _ => (hmaps i hi).1⟩, hfix⟩
  -- paper: "redefine tp^𝔅(a, v_{w_i}) := tp^𝔄(a, w_i) for all i ∈ J, and fix v_{w_i} as the
  -- new witness of a for χ_i."
  choose! f hf using hclass
  -- paper: "This is legitimate: the old and the new 2-type agree on the 1-types of both
  -- arguments, both place y to the right of x, and neither contains an S₂-atom."
  have hlegit : ∀ a c, Confine.src 𝔄 f a c ≠ c →
      Confine.tp 𝔄 c = Confine.tp 𝔄 (Confine.src 𝔄 f a c) ∧
      (∃ s, Confine.Beyond 𝔄 s a c ∧ Confine.Beyond 𝔄 s a (Confine.src 𝔄 f a c)) ∧
      Remote O 𝔄.str a c ∧ Remote O 𝔄.str a (Confine.src 𝔄 f a c) :=
    Confine.step11 𝔄 f hf hsplit
  -- paper: "So ⪯₁, ⪯₂, S₂ and all 1-types survive, 𝔅 is again ordered, and the imposed
  -- 2-type is realised in 𝔄 and hence entails χ."
  have hsurv : ∀ a, tp1 O (scott χ χs) 𝔄.str a =
      tp1 O (scott χ χs) (Confine.rebound 𝔄 f) a := Confine.step12 hnf 𝔄 f hlegit
  have hord : Ordered O (Confine.rebound 𝔄 f) := 𝔄.ordered
  have hχ : TypesEntail 𝔄.str χ := Confine.step13 hnf 𝔄
  -- paper: "Every pair touched above has one endpoint outside W₀ ∪ W₁ and the other inside
  -- W₀."
  have htouched : ∀ a c, Confine.src 𝔄 f a c ≠ c →
      a ∉ Confine.court 𝔄 ∪ Confine.W₁ 𝔄 ∧ c ∈ Confine.court 𝔄 :=
    Confine.step14 𝔄 f hf hsplit
  -- the end of the paper's sentence "So ⪯₁, ⪯₂, S₂ …" above, "the imposed 2-type is realised
  -- in 𝔄 and hence entails χ", for `𝔅`, is `hχ𝔅` below. It rests on `htp2`: every pair of
  -- `𝔅` has the `2`-type that the redefinition gives it, the imposed one, or its own if the
  -- pair is untouched ("𝔅 differs from 𝔄 only in the 2-types … that we now redefine"); that
  -- the redefinition does so is taken for granted in the paper (`tp2_rebound`). It is proved
  -- here, after the sentence "Every pair touched above …", which it needs: a pair touched
  -- from both endpoints would get the `2`-type imposed from neither
  -- not in the paper: an untouched pair of `𝔅` satisfies `χ` as well, by its own `2`-type
  have htp2 : ∀ b c, tp2 O (scott χ χs) (Confine.rebound 𝔄 f) b c =
      tp2 O (scott χ χs) 𝔄.str (Confine.src 𝔄 f c b) (Confine.src 𝔄 f b c) :=
    Confine.tp2_rebound hnf 𝔄 f hlegit htouched
  have hχ𝔄 : ∀ a b, 𝔄.str.Sat (asg a b) χ := by
    intro a b
    by_cases hab : a = b
    · rw [← hab]
      exact hχ.1 a
    · exact hχ.2 a b hab
  have hχ𝔅 : ∀ a b, (Confine.rebound 𝔄 f).Sat (asg a b) χ := fun a b =>
    (Confine.sat_of_tp2 hnf 𝔄.str (Confine.rebound 𝔄 f) χ (Or.inl rfl) a b _ _
      (htp2 a b)).mpr (hχ𝔄 _ _)
  -- paper: "The witnesses of the elements of W₀ lie in W₀ ∪ W₁, those of W₁ in W."
  have hwit₀ : ∀ b ∈ Confine.court 𝔄, ∀ i, 𝔄.wit b i ∈ Confine.court 𝔄 ∪ Confine.W₁ 𝔄 :=
    fun b hb i => (Classical.em (𝔄.wit b i ∈ Confine.court 𝔄)).imp id
      fun h => ⟨h, b, hb, i, rfl⟩
  have hwit₁ : ∀ b ∈ Confine.W₁ 𝔄, ∀ i, 𝔄.wit b i ∈ Confine.W 𝔄 :=
    fun b hb i => (Classical.em (𝔄.wit b i ∈ Confine.court 𝔄 ∪ Confine.W₁ 𝔄)).imp id
      fun h => ⟨h, b, hb, i, rfl⟩
  -- for every element `a` and its new witness for `χ_i`: their pair takes its `2`-type from
  -- the pair of `a` and its old witness and is not touched from the witness, the new witness
  -- differs from `a`, and it lies in `W` if it is remote from `a`
  have hnew : ∀ a i,
      Confine.src 𝔄 f a (Confine.newWit 𝔄 f a i) = 𝔄.wit a i ∧
      Confine.src 𝔄 f (Confine.newWit 𝔄 f a i) a = a ∧
      Confine.newWit 𝔄 f a i ≠ a ∧
      (Remote O 𝔄.str a (Confine.newWit 𝔄 f a i) → Confine.newWit 𝔄 f a i ∈ Confine.W 𝔄) := by
    intro a i
    by_cases ha : a ∈ Confine.court 𝔄 ∪ Confine.W₁ 𝔄
    · -- paper: "So no witness pair of an element of W₀ ∪ W₁ is ever touched, and each such
      -- element keeps all its witnesses inside W."
      have hv : Confine.newWit 𝔄 f a i = 𝔄.wit a i := if_neg fun h => h.1 ha
      have hσ₁ : Confine.src 𝔄 f a (𝔄.wit a i) = 𝔄.wit a i :=
        Classical.not_not.mp fun h => (htouched _ _ h).1 ha
      have hσ₂ : Confine.src 𝔄 f (𝔄.wit a i) a = a :=
        Classical.not_not.mp fun h => (htouched _ _ h).1 (hwit₀ a (htouched _ _ h).2 i)
      have hin : 𝔄.wit a i ∈ Confine.W 𝔄 :=
        ha.elim (fun h => Or.inl (hwit₀ a h i)) (fun h => hwit₁ a h i)
      rw [hv]
      exact ⟨hσ₁, hσ₂, 𝔄.wit_ne a i, fun _ => hin⟩
    · -- paper: "Finally, take an element a outside W₀ ∪ W₁."
      have hσ₂ : ∀ c, Confine.src 𝔄 f c a = a :=
        fun c => Classical.not_not.mp fun h => ha (Or.inl (htouched _ _ h).2)
      by_cases hi : Close O 𝔄.str a (𝔄.wit a i)
      · -- paper: "Its close witnesses survive, since no element close to a is ever picked as
        -- a target v_w."
        have hv : Confine.newWit 𝔄 f a i = 𝔄.wit a i := if_neg fun h => h.2.2 hi
        have hσ₁ : Confine.src 𝔄 f a (𝔄.wit a i) = 𝔄.wit a i :=
          Classical.not_not.mp fun h => (hlegit a _ h).2.2.1.2 hi
        rw [hv]
        exact ⟨hσ₁, hσ₂ _, 𝔄.wit_ne a i, fun h => absurd hi h.2⟩
      · -- paper: "Its remote witnesses now lie in W₀ and still witness their demands."
        have hrem : 𝔄.RemoteWitness a i := ⟨(𝔄.wit_ne a i).symm, hi⟩
        -- paper: "Indeed, distinct witnesses of one class get distinct targets, and distinct
        -- classes pick targets from disjoint sets: these belong to distinct 1-types, or, for
        -- one α with at least 2m+4 realisations, one set consists of the m+2 leftmost and
        -- the other of the m+2 rightmost ones."
        have hinj : ∀ i j, 𝔄.RemoteWitness a i → 𝔄.RemoteWitness a j →
            Confine.newWit 𝔄 f a i = Confine.newWit 𝔄 f a j → 𝔄.wit a i = 𝔄.wit a j :=
          Confine.step16 𝔄 f hf hsplit a ha
        -- the sentence "Its remote witnesses now lie in W₀ …" above, from its reason `hinj`:
        -- a target is the new witness for one old witness only, whose pair with `a` gives the
        -- pair of `a` and the target its `2`-type
        obtain ⟨hc, hr, hσ₁⟩ := Confine.step15 𝔄 f hf hsplit a ha hinj i hrem
        exact ⟨hσ₁, hσ₂ _, fun h => hr.1 h.symm, fun _ => Or.inl (Or.inl hc)⟩
  -- paper: "Together with |W| = O(|φ|³ N₁) this proves the lemma."
  -- every element keeps its witnesses: the pair of `a` and its new witness for `χ_i` has the
  -- `2`-type of the pair of `a` and its old witness
  have hsat : ∀ a i, (Confine.rebound 𝔄 f).Sat (asg a (Confine.newWit 𝔄 f a i)) (χs i) :=
    fun a i => (Confine.sat_of_tp2 hnf 𝔄.str (Confine.rebound 𝔄 f) (χs i) (Or.inr ⟨i, rfl⟩)
      a (Confine.newWit 𝔄 f a i) a (𝔄.wit a i)
      ((htp2 a (Confine.newWit 𝔄 f a i)).trans
        (by rw [(hnew a i).1, (hnew a i).2.1]))).mpr (𝔄.wit_sat a i)
  -- not in the paper: `𝔅` is ordered, its types entail `χ`, and every element has its
  -- witnesses; so `𝔅` is a model of the sentence
  have hmod : (Confine.rebound 𝔄 f).Models (scott χ χs) :=
    Confine.models_of_conditions hnf (Confine.rebound 𝔄 f) hord
      ⟨fun a => hχ𝔅 a a, fun a b _ => hχ𝔅 a b⟩
      fun a => ⟨Confine.newWit 𝔄 f a, fun i => ⟨(hnew a i).2.2.1, hsat a i⟩⟩
  exact ⟨{ str := Confine.rebound 𝔄 f, ordered := hord, models := hmod, le₂ := 𝔄.le₂,
           le₂_linear := 𝔄.le₂_linear, le₂_succ := 𝔄.le₂_succ, wit := Confine.newWit 𝔄 f,
           wit_ne := fun a i => (hnew a i).2.2.1, wit_sat := hsat },
    Confine.W 𝔄, (hW.trans (Nat.mul_le_mul_left _ hW₀)).trans hO,
    fun b hb => Or.inl (Or.inl (hbot b hb)), fun b hb => Or.inl (Or.inl (htop b hb)),
    fun a i h => (hnew a i).2.2.2 h, hsurv, rfl, rfl, rfl⟩

end Lax238815Proofs
