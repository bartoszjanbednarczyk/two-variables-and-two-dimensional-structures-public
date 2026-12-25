import Mathlib.Tactic
import Lax238815.ModelGluing
import Lax238815.ModelLine
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.LineFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The lines of a model satisfy the gluing rules

Let `a₁ ≺₂ ⋯ ≺₂ aₖ` enumerate a finite model `𝔄` of a sentence in Scott normal form over
`⪯₁`, `⪯₂` and `S₂`. The lines `pl(a₁), …, pl(aₖ)` of the model satisfy the gluing rules.
In the paper's proof, only `s = aᵢ₊₁` changes sides between the lines of `aᵢ` and of `s`;
this drives (G4), via the identities `η(X) = η(η(X))` and `η(X ∪ {s}) = η(η(X) ∪ {s})`, and
(G3), by going through the parts of a line. (G1) holds as `s` is the `S₂`-successor of `aᵢ`,
and (G2) as both lines are induced substructures of `𝔄` and restrict its witnessing sets.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures Lax238815.Types
open Lax238815.ScottNormalForm Lax238815.ProcessingLine Lax238815.LinesOfModel
open Lax238815.GluingRules

/-- Consecutive elements `a`, `s` of the enumeration: `a ≺₂ s`, and every element is
below `a` or above `s`. -/
theorem ModelGluing.consecutive {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as)
    (i : ℕ) (a s : A) (ha : as[i]? = some a) (hs : as[i + 1]? = some s) :
    strict (𝔄.str.ord (.le 2)) a s ∧
      ∀ c, 𝔄.str.ord (.le 2) c a ∨ 𝔄.str.ord (.le 2) s c := by
  have hlin := LineFacts.le₂_linear 𝔄
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hs
  have hpair := List.pairwise_iff_getElem.1 hsorted
  refine ⟨hpair i (i + 1) hi hi' (Nat.lt_succ_self i), fun c => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall c)
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact Or.inl (hpair j i hj hi h).1
  · subst h
    exact Or.inl (hlin.refl _)
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · subst h'
      exact Or.inr (hlin.refl _)
    · exact Or.inr (hpair (i + 1) j hi' hj h').1

/-- In a finite linear order, if `c` has at least `k` elements of `X` to its left, then at
least `k` of them are among the `k` leftmost elements of `X`. The elements of `X` to the
left of `c` are counted by their rank, the number of elements of `X` to their left: ranks
are pairwise different and smaller than the number of these elements, so all ranks below
`k` occur. -/
theorem ModelGluing.many_small {A : Type} [Finite A] (le : A → A → Prop)
    (hle : IsLinOrd le) (k : ℕ) (X : Set A) (c : A)
    (hc : k ≤ {d | d ∈ X ∧ strict le d c}.ncard) :
    k ≤ {d | d ∈ extremal le k .min X ∧ strict le d c}.ncard := by
  classical
  let S : Finset A := (Set.toFinite {d | d ∈ X ∧ strict le d c}).toFinset
  have hS : ∀ d, d ∈ S ↔ d ∈ X ∧ strict le d c := fun d =>
    Set.Finite.mem_toFinset (Set.toFinite {d | d ∈ X ∧ strict le d c})
  have hScard : k ≤ S.card := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact hc
  let r : A → ℕ := fun d => (S.filter (fun e => strict le e d)).card
  have hirr : ∀ d, d ∉ S.filter (fun e => strict le e d) := fun d h =>
    (Finset.mem_filter.1 h).2.2 (Finset.mem_filter.1 h).2.1
  have hmono : ∀ d ∈ S, ∀ d', strict le d d' → r d < r d' := by
    intro d hd d' hdd'
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2
      ⟨d, Finset.mem_filter.2 ⟨hd, hdd'⟩, hirr d⟩
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, FormulaFacts.strict_trans hle he.2 hdd'⟩
  have hinj : Set.InjOn r S := by
    intro d hd d' hd' hrr
    by_contra hne
    rcases hle.total d d' with h | h
    · exact (hmono d hd d' ⟨h, fun h' => hne (hle.antisymm d d' h h')⟩).ne hrr
    · exact (hmono d' hd' d ⟨h, fun h' => hne (hle.antisymm d d' h' h)⟩).ne' hrr
  have hlt : ∀ d ∈ S, r d < S.card := by
    intro d hd
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨d, hd, hirr d⟩
  have himg : S.image r = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (hlt d hd)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  let T : Finset A := S.filter (fun d => r d < k)
  have hTcard : k ≤ T.card := by
    have hsub : Finset.range k ⊆ T.image r := by
      intro j hj
      have hj' : j ∈ S.image r := by
        rw [himg]
        exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hj) hScard)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hj'
      exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨hd, Finset.mem_range.1 hj⟩, rfl⟩
    calc k = (Finset.range k).card := (Finset.card_range k).symm
      _ ≤ (T.image r).card := Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
  have hTsub : (↑T : Set A) ⊆ {d | d ∈ extremal le k .min X ∧ strict le d c} := by
    intro d hd
    have hd' := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
    have hdS := (hS d).1 hd'.1
    refine ⟨⟨hdS.1, ?_⟩, hdS.2⟩
    have hrank : {e | e ∈ X ∧ strict le e d} = ↑(S.filter (fun e => strict le e d)) := by
      ext e
      rw [Finset.mem_coe, Finset.mem_filter, hS]
      exact ⟨fun h => ⟨⟨h.1, FormulaFacts.strict_trans hle h.2 hdS.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    rw [hrank, Set.ncard_coe_finset]
    exact hd'.2
  calc k ≤ T.card := hTcard
    _ = (↑T : Set A).ncard := (Set.ncard_coe_finset T).symm
    _ ≤ _ := Set.ncard_le_ncard hTsub (Set.toFinite _)

/-- The identity `min(X ∪ T) = min(min(X) ∪ T)` for the `k` leftmost elements. -/
theorem ModelGluing.extremal_union_min {A : Type} [Finite A] (le : A → A → Prop)
    (hle : IsLinOrd le) (k : ℕ) (X T : Set A) :
    extremal le k .min (X ∪ T) = extremal le k .min (extremal le k .min X ∪ T) := by
  have hsub : extremal le k .min X ∪ T ⊆ X ∪ T :=
    Set.union_subset_union_left T (LineFacts.extremal_subset le k .min X)
  ext b
  constructor
  · intro hb
    have hbmem : b ∈ extremal le k .min X ∪ T := by
      rcases hb.1 with h | h
      · exact Or.inl (LineFacts.extremal_anti le k .min Set.subset_union_left h hb)
      · exact Or.inr h
    exact LineFacts.extremal_anti le k .min hsub hbmem hb
  · intro hb
    refine ⟨hsub hb.1, lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) hb.2⟩
    rintro c ⟨hc, hcb⟩
    refine ⟨?_, hcb⟩
    rcases hc with hcX | hcT
    · left
      by_contra hcE
      have h1 : k ≤ {d | d ∈ X ∧ strict le d c}.ncard := by
        by_contra hlt
        exact hcE ⟨hcX, not_le.1 hlt⟩
      have h2 := ModelGluing.many_small le hle k X c h1
      have h3 : {d | d ∈ extremal le k .min X ∧ strict le d c}.ncard ≤
          {c | c ∈ extremal le k .min X ∪ T ∧ strict le c b}.ncard :=
        Set.ncard_le_ncard
          (fun d hd => ⟨Or.inl hd.1, FormulaFacts.strict_trans hle hd.2 hcb⟩) (Set.toFinite _)
      exact absurd hb.2 (not_lt.2 (h2.trans h3))
    · exact Or.inr hcT

/-- The set `T_{i,α}` is `{s}` or empty. -/
theorem ModelGluing.crossing_cases {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (α : Set (Atom ν κ)) :
    crossing (scott χ χs) (𝔄.lineOf a) (𝔄.lineOf s) α = {s} ∨
      crossing (scott χ χs) (𝔄.lineOf a) (𝔄.lineOf s) α = ∅ := by
  by_cases h : tp1 O (scott χ χs) 𝔄.str s = α
  · left
    ext b
    exact ⟨fun hb => hb.1, fun hb => ⟨hb, h⟩⟩
  · right
    ext b
    exact ⟨fun hb => h hb.2, fun hb => hb.elim⟩

/-- As only `s` changes sides, the elements of `1`-type `α` below the line of `s` are those
below the line of `a` together with `T_{i,α}`, and the elements of `1`-type `α` above the
line of `a` are those above the line of `s` together with `T_{i,α}`. -/
theorem ModelGluing.ofType_side {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (α : Set (Atom ν κ)) :
    𝔄.ofType α (𝔄.side s .below) =
        𝔄.ofType α (𝔄.side a .below) ∪ crossing (scott χ χs) (𝔄.lineOf a) (𝔄.lineOf s) α ∧
      𝔄.ofType α (𝔄.side a .above) =
        𝔄.ofType α (𝔄.side s .above) ∪ crossing (scott χ χs) (𝔄.lineOf a) (𝔄.lineOf s) α := by
  constructor
  · ext b
    by_cases hbs : b = s
    · subst hbs
      exact ⟨fun h => Or.inr ⟨rfl, h.2⟩,
        fun h => h.elim (fun h' => absurd h'.1 hsides.2.1) (fun h' => ⟨hsides.2.2, h'.2⟩)⟩
    · exact ⟨fun h => Or.inl ⟨(hsides.1 b hbs .below).2 h.1, h.2⟩,
        fun h => h.elim (fun h' => ⟨(hsides.1 b hbs .below).1 h'.1, h'.2⟩)
          (fun h' => absurd h'.1 hbs)⟩
  · ext b
    by_cases hbs : b = s
    · subst hbs
      exact ⟨fun h => Or.inr ⟨rfl, h.2⟩,
        fun h => h.elim (fun h' => absurd hsides.2.2 h'.1) (fun h' => ⟨hsides.2.1, h'.2⟩)⟩
    · exact ⟨fun h => Or.inl ⟨(hsides.1 b hbs .above).1 h.1, h.2⟩,
        fun h => h.elim (fun h' => ⟨(hsides.1 b hbs .above).2 h'.1, h'.2⟩)
          (fun h' => absurd h'.1 hbs)⟩

/-- For a `1`-type `α`, the elements of `B_c^{δ,η}` of `1`-type `α` are the extremal
elements of `A_c^δ(α)`. -/
theorem ModelGluing.ofType_B {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) (c : A) (δ : Side)
    (η : Extreme) {α : Set (Atom ν κ)} (hα : α ∈ oneTypes O (scott χ χs)) :
    (𝔄.lineOf c).ofType (scott χ χs) α ((𝔄.lineOf c).B δ η) =
      extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side c δ)) := by
  ext b
  constructor
  · rintro ⟨⟨α', _, hb⟩, hbα⟩
    have hα' : α' = α := (LineFacts.extremal_subset _ _ _ _ hb).2.symm.trans hbα
    subst hα'
    exact hb
  · intro hb
    exact ⟨⟨α, hα, hb⟩, (LineFacts.extremal_subset _ _ _ _ hb).2⟩

/-- Not in the paper: the gluing rules are stated for sequences of processing lines, and
every `λᵢ` is a processing line by Lemma 6.5.

Paper uses: Lax238815.ModelLine.model_line -/
theorem ModelGluing.lines_are_processing_lines {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (as : List A) :
    ∀ ℓ ∈ as.map 𝔄.lineOf, IsProcessingLine χ χs ℓ := by
  intro ℓ hℓ
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hℓ
  exact Lax238815.ModelLine.model_line χ χs hφ A 𝔄 a

/-- The line of the bottommost element is initial, and the line of the topmost element is
final.

Paper: "The first and last lines are initial and final, as $\ela_1$ is bottommost
and~$\ela_k$ topmost."
Paper uses: none -/
theorem ModelGluing.step1 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as) :
    (∀ ℓ, (as.map 𝔄.lineOf).head? = some ℓ → Initial ℓ) ∧
      (∀ ℓ, (as.map 𝔄.lineOf).getLast? = some ℓ → Final ℓ) := by
  have hlin := LineFacts.le₂_linear 𝔄
  constructor
  · intro ℓ hℓ
    rw [List.head?_map, Option.map_eq_some_iff] at hℓ
    obtain ⟨a, ha, rfl⟩ := hℓ
    obtain ⟨rest, rfl⟩ : ∃ rest, as = a :: rest := by
      cases as with
      | nil => simp at ha
      | cons a' rest => exact ⟨rest, by simpa using ha⟩
    rw [List.pairwise_cons] at hsorted
    ext b
    constructor
    · rintro ⟨_, hba⟩
      rcases List.mem_cons.1 (hall b) with h | h
      · exact h
      · exact absurd hba (hsorted.1 b h).2
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨Or.inl rfl, hlin.refl a⟩
  · intro ℓ hℓ
    rw [List.getLast?_map, Option.map_eq_some_iff] at hℓ
    obtain ⟨a, ha, rfl⟩ := hℓ
    obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.1 ha
    rw [List.pairwise_append] at hsorted
    ext b
    constructor
    · rintro ⟨_, hab⟩
      rcases List.mem_append.1 (hall b) with h | h
      · exact hab.2 (hsorted.2.2 b h a (List.mem_singleton_self a)).1
      · rw [List.mem_singleton.1 h] at hab
        exact hab.2 hab.1
    · intro h
      exact h.elim

/-- Every element other than `s = aᵢ₊₁` is on the same side of the line of `aᵢ` and of the
line of `s`, whilst `s` is above the former and below the latter.

Paper: "Only~$\els$ changes sides between the two lines."
Paper uses: none -/
theorem ModelGluing.step2 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as)
    (i : ℕ) (a s : A) (ha : as[i]? = some a) (hs : as[i + 1]? = some s) :
    (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below := by
  have hlin := LineFacts.le₂_linear 𝔄
  obtain ⟨hlt, hbetween⟩ := ModelGluing.consecutive 𝔄 as hsorted hall i a s ha hs
  refine ⟨fun b hb δ => ?_, hlt.2, hlin.refl s⟩
  have key : 𝔄.str.ord (.le 2) b a ↔ 𝔄.str.ord (.le 2) b s := by
    constructor
    · intro h
      exact hlin.trans b a s h hlt.1
    · intro h
      rcases hbetween b with h' | h'
      · exact h'
      · exact absurd (hlin.antisymm b s h h') hb
  cases δ
  · exact key
  · exact not_congr key

/-- Consecutive elements of the enumeration are joined by an `S₂`-edge.

Paper: "The element~$\els$ is the $\pS_2$-successor of~$\ela_i$ in~$\strA$."
Paper uses: none -/
theorem ModelGluing.step3 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as)
    (i : ℕ) (a s : A) (ha : as[i]? = some a) (hs : as[i + 1]? = some s) :
    𝔄.str.ord (.succ 2) a s := by
  obtain ⟨hlt, hbetween⟩ := ModelGluing.consecutive 𝔄 as hsorted hall i a s ha hs
  rw [LineFacts.succ_eq 𝔄]
  refine ⟨hlt, ?_⟩
  rintro ⟨c, hac, hcs⟩
  rcases hbetween c with h | h
  · exact hac.2 h
  · exact hcs.2 h

/-- The rule (G1) for the lines of `aᵢ` and of `s`.

Paper: "Both lines contain these elements and inherit their $\pS_2$-edge,
giving~\ref{cond:succession}."
Paper uses: none -/
theorem ModelGluing.step4 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A) (hS : 𝔄.str.ord (.succ 2) a s) :
    ((𝔄.lineOf a).a ∈ (𝔄.lineOf a).dom ∩ (𝔄.lineOf s).dom ∧
        (𝔄.lineOf s).a ∈ (𝔄.lineOf a).dom ∩ (𝔄.lineOf s).dom) ∧
      ((𝔄.lineOf a).str.ord (.succ 2) (𝔄.lineOf a).a (𝔄.lineOf s).a ∧
        (𝔄.lineOf s).str.ord (.succ 2) (𝔄.lineOf a).a (𝔄.lineOf s).a) := by
  exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inl hS))⟩, ⟨Or.inr (Or.inl hS), Or.inl rfl⟩⟩,
    hS, hS⟩

/-- The `k` leftmost (rightmost) elements of `X ∪ {s}` are those of `η(X) ∪ {s}`: the second
identity of the sentence.

Paper: "For both $\eta \in \set{\min,\max}$ and any finite ordered set~$\rmX$,
$\eta(\rmX) = \eta(\eta(\rmX))$ and
$\eta(\rmX \cup \set{\els}) = \eta(\eta(\rmX) \cup \set{\els})$."
Paper uses: none -/
theorem ModelGluing.step5 {A : Type} [Finite A] (le : A → A → Prop) (hle : IsLinOrd le)
    (k : ℕ) (η : Extreme) (X : Set A) (s : A) :
    extremal le k η (X ∪ {s}) = extremal le k η (extremal le k η X ∪ {s}) := by
  cases η
  · exact ModelGluing.extremal_union_min le hle k X {s}
  · have hle' : IsLinOrd (fun a b => le b a) :=
      ⟨hle.refl, fun a b h h' => hle.antisymm a b h' h,
        fun a b c h h' => hle.trans c b a h' h, fun a b => hle.total b a⟩
    exact ModelGluing.extremal_union_min (fun a b => le b a) hle' k X {s}

/-- The `k` leftmost (rightmost) elements of `X` are those of `η(X)`: the first identity of
the sentence.

Paper: "For both $\eta \in \set{\min,\max}$ and any finite ordered set~$\rmX$,
$\eta(\rmX) = \eta(\eta(\rmX))$ and
$\eta(\rmX \cup \set{\els}) = \eta(\eta(\rmX) \cup \set{\els})$."
Paper uses: none -/
theorem ModelGluing.extremal_idem {A : Type} [Finite A] (le : A → A → Prop)
    (k : ℕ) (η : Extreme) (X : Set A) :
    extremal le k η X = extremal le k η (extremal le k η X) := by
  ext b
  constructor
  · intro hb
    exact LineFacts.extremal_anti le k η (LineFacts.extremal_subset le k η X) hb hb
  · intro hb
    exact LineFacts.extremal_subset le k η _ hb

/-- The rule (G4) for the lines of `aᵢ` and of `s`: the two equations, for the extremal
sets below and above the line.

Paper: "On both sides of the two lines, the second identity for the $1$-type of~$\els$
and the first for all other $1$-types give~\ref{cond:update}."

Not in the paper: why the first identity serves the other `1`-types. For a `1`-type `α`
other than that of `s`, the set `T_{i,α}` is empty and, as only `s` changes sides, both
equations read `η(X) = η(η(X))`.

Paper uses: none -/
theorem ModelGluing.step6 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (hid : ∀ η X, extremal (𝔄.str.ord (.le 1)) (m + 1) η (X ∪ {s}) =
      extremal (𝔄.str.ord (.le 1)) (m + 1) η
        (extremal (𝔄.str.ord (.le 1)) (m + 1) η X ∪ {s}))
    (hid₀ : ∀ η X, extremal (𝔄.str.ord (.le 1)) (m + 1) η X =
      extremal (𝔄.str.ord (.le 1)) (m + 1) η (extremal (𝔄.str.ord (.le 1)) (m + 1) η X)) :
    (∀ α ∈ oneTypes O (scott χ χs), ∀ η,
      (𝔄.lineOf s).ofType (scott χ χs) α ((𝔄.lineOf s).B .below η) =
        (𝔄.lineOf a).extreme (m + 1) η
          ((𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).B .below η) ∪
            crossing (scott χ χs) (𝔄.lineOf a) (𝔄.lineOf s) α)) ∧
    (∀ α ∈ oneTypes O (scott χ χs), ∀ η,
      (𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).B .above η) =
        (𝔄.lineOf s).extreme (m + 1) η
          ((𝔄.lineOf s).ofType (scott χ χs) α ((𝔄.lineOf s).B .above η) ∪
            crossing (scott χ χs) (𝔄.lineOf a) (𝔄.lineOf s) α)) := by
  constructor
  · intro α hα η
    rw [ModelGluing.ofType_B 𝔄 s .below η hα, ModelGluing.ofType_B 𝔄 a .below η hα,
      (ModelGluing.ofType_side 𝔄 a s hsides α).1]
    rcases ModelGluing.crossing_cases 𝔄 a s α with h | h
    · rw [h]
      exact hid η _
    · rw [h, Set.union_empty, Set.union_empty]
      exact hid₀ η _
  · intro α hα η
    rw [ModelGluing.ofType_B 𝔄 a .above η hα, ModelGluing.ofType_B 𝔄 s .above η hα,
      (ModelGluing.ofType_side 𝔄 a s hsides α).2]
    rcases ModelGluing.crossing_cases 𝔄 a s α with h | h
    · rw [h]
      exact hid η _
    · rw [h, Set.union_empty, Set.union_empty]
      exact hid₀ η _

/-- An extremal element of `X` other than `s` is extremal in `X ∖ {s}`, and an element of
`X` that is not extremal in `X` is not extremal in `X ∪ {s}`.

Paper: "Deleting~$\els$ preserves every other extremal element, while adding it
cannot make a non-extremal element extremal."
Paper uses: none -/
theorem ModelGluing.step7 {A : Type} [Finite A] (le : A → A → Prop) (k : ℕ) (s : A) :
    (∀ η X b, b ∈ extremal le k η X → b ≠ s → b ∈ extremal le k η (X \ {s})) ∧
      (∀ η X b, b ∈ X → b ∉ extremal le k η X → b ∉ extremal le k η (X ∪ {s})) := by
  refine ⟨fun η X b hb hbs => ?_, fun η X b hbX hb hb' => ?_⟩
  · exact LineFacts.extremal_anti le k η Set.sdiff_subset
      ⟨LineFacts.extremal_subset le k η X hb, hbs⟩ hb
  · exact hb (LineFacts.extremal_anti le k η Set.subset_union_left hbX hb')

/-- An extremal element of the first line that is above it and differs from `s` is extremal
in the second line.

Paper: "If it is extremal, it remains so in $\lambda_{i+1}$."
Paper uses: none -/
theorem ModelGluing.step8 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (hdel : ∀ η X b, b ∈ extremal (𝔄.str.ord (.le 1)) (m + 1) η X → b ≠ s →
      b ∈ extremal (𝔄.str.ord (.le 1)) (m + 1) η (X \ {s}))
    (b : A) (hb : b ∈ (𝔄.lineOf a).above \ {s}) :
    b ∈ 𝔄.Ball a → b ∈ 𝔄.Ball s := by
  rintro ⟨δ, η, α, hα, hbα⟩
  have hbside := (LineFacts.extremal_subset _ _ _ _ hbα).1
  cases δ with
  | below => exact absurd hbside hb.1.2.2
  | above =>
    refine ⟨.above, η, α, hα, ?_⟩
    have hset : 𝔄.ofType α (𝔄.side s .above) = 𝔄.ofType α (𝔄.side a .above) \ {s} := by
      ext x
      constructor
      · rintro ⟨hx, hxα⟩
        have hxs : x ≠ s := fun h => hx (by rw [h]; exact hsides.2.2)
        exact ⟨⟨(hsides.1 x hxs .above).2 hx, hxα⟩, hxs⟩
      · rintro ⟨⟨hx, hxα⟩, hxs⟩
        exact ⟨(hsides.1 x hxs .above).1 hx, hxα⟩
    rw [hset]
    exact hdel η _ b hbα hb.2

/-- A witness of `aᵢ`, or of an element of `Cᵢ^{↑,×}`, that is above the first line and
differs from `s` is extremal in the second line or belongs to `Cᵢ₊₁^{↑,wst}`.

Paper: "Now, if $\elb$ is a witness of~$\ela_i$ or of an element
of~$\domC_i^{\uparrow,\times}$, it lies in~$\domB_{i+1}$ or
$\domC_{i+1}^{\uparrow,\mathrm{wst}}$."
Paper uses: none -/
theorem ModelGluing.step9 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (b : A) (hb : b ∈ (𝔄.lineOf a).above \ {s}) :
    (b ∈ 𝔄.wst a ∨ ∃ c ∈ 𝔄.Ccross a .above, b ∈ 𝔄.wst c) →
      b ∈ 𝔄.Ball s ∨ b ∈ 𝔄.Cwst s .above := by
  intro h
  by_cases hB : b ∈ 𝔄.Ball s
  · exact Or.inl hB
  · right
    have hbs : b ∈ 𝔄.side s .above := (hsides.1 b hb.2 .above).1 hb.1.2.2
    have key : ∀ c, c ∈ 𝔄.side a .below → b ∈ 𝔄.wst c → b ∈ 𝔄.Cwst s .above := by
      intro c hca hbc
      have hcs : c ≠ s := fun h => hsides.2.1 (by rw [← h]; exact hca)
      have hcside : c ∈ 𝔄.side s .below := (hsides.1 c hcs .below).1 hca
      exact ⟨⟨c, ⟨hcside, b, hbc, hbs, hB⟩, hbc⟩, hbs, hB⟩
    rcases h with h | ⟨c, hc, hbc⟩
    · exact key a ((LineFacts.le₂_linear 𝔄).refl a) h
    · exact key c hc.1 hbc

/-- An element of `Cᵢ^{↓,×}` that is above the first line and differs from `s` belongs to
`Cᵢ₊₁^{↓,×}`.

Paper: "Lastly, if $\elb \in \domC_i^{\downarrow,\times}$, its non-extremal witness
below the first line remains non-extremal below the second, so
$\elb \in \domC_{i+1}^{\downarrow,\times}$."
Paper uses: none -/
theorem ModelGluing.step10 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (hadd : ∀ η X b, b ∈ X → b ∉ extremal (𝔄.str.ord (.le 1)) (m + 1) η X →
      b ∉ extremal (𝔄.str.ord (.le 1)) (m + 1) η (X ∪ {s}))
    (b : A) (hb : b ∈ (𝔄.lineOf a).above \ {s}) :
    b ∈ 𝔄.Ccross a .below → b ∈ 𝔄.Ccross s .below := by
  rintro ⟨_, w, hw, hwa, hwB⟩
  have hws : w ≠ s := fun h => hsides.2.1 (by rw [← h]; exact hwa)
  have hwside : w ∈ 𝔄.side s .below := (hsides.1 w hws .below).1 hwa
  have hbs : b ∈ 𝔄.side s .above := (hsides.1 b hb.2 .above).1 hb.1.2.2
  refine ⟨hbs, w, hw, hwside, ?_⟩
  rintro ⟨δ, η, α, hα, hwα⟩
  have hwδ := LineFacts.extremal_subset _ _ _ _ hwα
  cases δ with
  | above => exact hwδ.1 hwside
  | below =>
    apply hwB
    refine ⟨.below, η, α, hα, ?_⟩
    by_contra hne
    rw [(ModelGluing.ofType_side 𝔄 a s hsides α).1] at hwα
    rcases ModelGluing.crossing_cases 𝔄 a s α with h | h
    · rw [h] at hwα
      exact hadd η (𝔄.ofType α (𝔄.side a .below)) w ⟨hwa, hwδ.2⟩ hne hwα
    · rw [h, Set.union_empty] at hwα
      exact hne hwα

/-- An element of the first line that is above it and differs from `s` is extremal, or a
witness of `aᵢ` or of an element of `Cᵢ^{↑,×}`, or an element of `Cᵢ^{↓,×}`.

Paper: "These cases exhaust~$\domP_i^{\uparrow} \setminus \set{\els}$ and prove the
first inclusion in~\ref{cond:persistence}."
Paper uses: none -/
theorem ModelGluing.step11 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A) (hS : 𝔄.str.ord (.succ 2) a s)
    (b : A) (hb : b ∈ (𝔄.lineOf a).above \ {s}) :
    b ∈ 𝔄.Ball a ∨ (b ∈ 𝔄.wst a ∨ ∃ c ∈ 𝔄.Ccross a .above, b ∈ 𝔄.wst c) ∨
      b ∈ 𝔄.Ccross a .below := by
  have hlin := LineFacts.le₂_linear 𝔄
  have hab : strict (𝔄.str.ord (.le 2)) a b := hb.1.2
  rcases hb.1.1 with h | h | h | h | h | h
  · exact absurd (by rw [h]; exact hlin.refl a) hab.2
  · rw [LineFacts.succ_eq 𝔄] at h hS
    exact absurd (FormulaFacts.succ_unique hlin h hS) hb.2
  · rw [LineFacts.succ_eq 𝔄] at h
    exact absurd h.1.1 hab.2
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inl h
  · obtain ⟨δ, h | h⟩ := h
    · cases δ with
      | below => exact Or.inr (Or.inr h)
      | above => exact absurd h.1 hab.2
    · cases δ with
      | below => exact absurd h.2.1 hab.2
      | above =>
        obtain ⟨⟨c, hc, hbc⟩, _⟩ := h
        exact Or.inr (Or.inl (Or.inr ⟨c, hc, hbc⟩))

/-- An extremal element of the second line that is below it and differs from `s` is
extremal in the first line.

Paper: "An extremal element stays extremal when~$\els$ is removed."
Paper uses: none -/
theorem ModelGluing.step12 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (hdel : ∀ η X b, b ∈ extremal (𝔄.str.ord (.le 1)) (m + 1) η X → b ≠ s →
      b ∈ extremal (𝔄.str.ord (.le 1)) (m + 1) η (X \ {s}))
    (b : A) (hb : b ∈ (𝔄.lineOf s).below \ {s}) :
    b ∈ 𝔄.Ball s → b ∈ 𝔄.Ball a := by
  rintro ⟨δ, η, α, hα, hbα⟩
  have hbside := (LineFacts.extremal_subset _ _ _ _ hbα).1
  cases δ with
  | above => exact absurd hb.1.2 hbside
  | below =>
    refine ⟨.below, η, α, hα, ?_⟩
    have hset : 𝔄.ofType α (𝔄.side a .below) = 𝔄.ofType α (𝔄.side s .below) \ {s} := by
      ext x
      constructor
      · rintro ⟨hx, hxα⟩
        have hxs : x ≠ s := fun h => hsides.2.1 (by rw [← h]; exact hx)
        exact ⟨⟨(hsides.1 x hxs .below).1 hx, hxα⟩, hxs⟩
      · rintro ⟨⟨hx, hxα⟩, hxs⟩
        exact ⟨(hsides.1 x hxs .below).2 hx, hxα⟩
    rw [hset]
    exact hdel η _ b hbα hb.2

/-- A witness of `s`, or of an element of `Cᵢ₊₁^{↓,×}`, that is below the second line and
differs from `s` is extremal in the first line or belongs to `Cᵢ^{↓,wst}`.

Paper: "Now, if $\elb$ is a witness of~$\els$ or of an element
of~$\domC_{i+1}^{\downarrow,\times}$, it lies in~$\domB_i$
or~$\domC_i^{\downarrow,\mathrm{wst}}$."
Paper uses: none -/
theorem ModelGluing.step13 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (b : A) (hb : b ∈ (𝔄.lineOf s).below \ {s}) :
    (b ∈ 𝔄.wst s ∨ ∃ c ∈ 𝔄.Ccross s .below, b ∈ 𝔄.wst c) →
      b ∈ 𝔄.Ball a ∨ b ∈ 𝔄.Cwst a .below := by
  intro h
  by_cases hB : b ∈ 𝔄.Ball a
  · exact Or.inl hB
  · right
    have hba : b ∈ 𝔄.side a .below := (hsides.1 b hb.2 .below).2 hb.1.2
    have key : ∀ c, c ∈ 𝔄.side a .above → b ∈ 𝔄.wst c → b ∈ 𝔄.Cwst a .below :=
      fun c hca hbc => ⟨⟨c, ⟨hca, b, hbc, hba, hB⟩, hbc⟩, hba, hB⟩
    rcases h with h | ⟨c, hc, hbc⟩
    · exact key s hsides.2.1 h
    · have hcs : c ≠ s := fun h => hc.1 (by rw [h]; exact hsides.2.2)
      exact key c ((hsides.1 c hcs .above).2 hc.1) hbc

/-- An element of `Cᵢ₊₁^{↑,×}` has a witness above the first line that is not extremal in
the first line.

Paper: "And again, if $\elb \in \domC_{i+1}^{\uparrow,\times}$, its non-extremal witness
above the line of $\lambda_{i+1}$ remains non-extremal above the line of $\lambda_i$."
Paper uses: none -/
theorem ModelGluing.step14 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below)
    (hadd : ∀ η X b, b ∈ X → b ∉ extremal (𝔄.str.ord (.le 1)) (m + 1) η X →
      b ∉ extremal (𝔄.str.ord (.le 1)) (m + 1) η (X ∪ {s}))
    (b : A) :
    b ∈ 𝔄.Ccross s .above → (𝔄.wst b ∩ (𝔄.side a .above \ 𝔄.Ball a)).Nonempty := by
  rintro ⟨_, w, hw, hws, hwB⟩
  have hne : w ≠ s := fun h => hws (by rw [h]; exact hsides.2.2)
  have hwa : w ∈ 𝔄.side a .above := (hsides.1 w hne .above).2 hws
  refine ⟨w, hw, hwa, ?_⟩
  rintro ⟨δ, η, α, hα, hwα⟩
  have hwδ := LineFacts.extremal_subset _ _ _ _ hwα
  cases δ with
  | below => exact hwa hwδ.1
  | above =>
    apply hwB
    refine ⟨.above, η, α, hα, ?_⟩
    by_contra hne'
    rw [(ModelGluing.ofType_side 𝔄 a s hsides α).2] at hwα
    rcases ModelGluing.crossing_cases 𝔄 a s α with h | h
    · rw [h] at hwα
      exact hadd η (𝔄.ofType α (𝔄.side s .above)) w ⟨hws, hwδ.2⟩ hne' hwα
    · rw [h, Set.union_empty] at hwα
      exact hne' hwα

/-- An element of the second line that is below it and differs from `s` is extremal, or a
witness of `s` or of an element of `Cᵢ₊₁^{↓,×}`, or an element of `Cᵢ₊₁^{↑,×}`, or the
element `aᵢ`.

Paper: "These cases exhaust~$\domP_{i+1}^{\downarrow} \setminus \set{\els}$ and prove
the second inclusion."

Not in the paper: why the cases are exhaustive. Of the other parts of `Pᵢ₊₁`, the
`S₂`-successor of `s`, `Cᵢ₊₁^{↓,×}` and `Cᵢ₊₁^{↑,wst}` lie above the line of `s`.

Paper uses: none -/
theorem ModelGluing.cases_below {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} {A : Type} (𝔄 : Model χ χs A) (a s : A)
    (hS : 𝔄.str.ord (.succ 2) a s) (b : A) (hb : b ∈ (𝔄.lineOf s).below \ {s}) :
    b ∈ 𝔄.Ball s ∨ (b ∈ 𝔄.wst s ∨ ∃ c ∈ 𝔄.Ccross s .below, b ∈ 𝔄.wst c) ∨
      b ∈ 𝔄.Ccross s .above ∨ b = a := by
  have hlin := LineFacts.le₂_linear 𝔄
  have hbs : 𝔄.str.ord (.le 2) b s := hb.1.2
  rcases hb.1.1 with h | h | h | h | h | h
  · exact absurd h hb.2
  · rw [LineFacts.succ_eq 𝔄] at h
    exact absurd hbs h.1.2
  · rw [LineFacts.succ_eq 𝔄] at h hS
    exact Or.inr (Or.inr (Or.inr (FormulaFacts.pred_unique hlin h hS)))
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inl h
  · obtain ⟨δ, h | h⟩ := h
    · cases δ with
      | below => exact absurd hbs h.1
      | above => exact Or.inr (Or.inr (Or.inl h))
    · cases δ with
      | below =>
        obtain ⟨⟨c, hc, hbc⟩, _⟩ := h
        exact Or.inr (Or.inl (Or.inr ⟨c, hc, hbc⟩))
      | above => exact absurd hbs h.2.1

/--
---
conclusion: Lax238815.ModelGluing.model_gluing
assumptions:
  - Lax238815.ModelLine.model_line
---
Between the lines of consecutive elements `aᵢ` and `s = aᵢ₊₁` only `s` changes sides, which
gives (G4), by the identities `η(X) = η(η(X))` and `η(X ∪ {s}) = η(η(X) ∪ {s})`, and (G3),
by going through the parts of a line. (G1) holds since `s` is the `S₂`-successor of `aᵢ`,
and (G2) since both lines are cut out of the model. The paper's proof cites no result: that
the `λᵢ` are processing lines, which the gluing rules presuppose, is Lemma 6.5, cited
beside this lemma in the proof of Lemma 6.7.
-/
theorem ModelGluing {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as) :
    Satisfied χ χs (as.map 𝔄.lineOf) := by
  -- not in the paper: the sequence has a line, as A is non-empty
  have hne : as.map 𝔄.lineOf ≠ [] := fun h =>
    List.ne_nil_of_mem (hall (Classical.arbitrary A)) (List.map_eq_nil_iff.1 h)
  -- not in the paper: the gluing rules are stated for processing lines, and the λᵢ are
  -- processing lines by Lemma 6.5
  have hlines : ∀ ℓ ∈ as.map 𝔄.lineOf, IsProcessingLine χ χs ℓ :=
    Lax238815Proofs.ModelGluing.lines_are_processing_lines χ χs hφ A 𝔄 as
  -- paper: "The first and last lines are initial and final, as a₁ is bottommost and aₖ
  -- topmost."
  have hends : (∀ ℓ, (as.map 𝔄.lineOf).head? = some ℓ → Initial ℓ) ∧
      (∀ ℓ, (as.map 𝔄.lineOf).getLast? = some ℓ → Final ℓ) :=
    Lax238815Proofs.ModelGluing.step1 𝔄 as hsorted hall
  refine ⟨hne, hlines, hends.1, hends.2, ?_⟩
  -- paper: "Fix i < k and put s := aᵢ₊₁."
  intro i ℓ ℓ' hi hi'
  rw [List.getElem?_map, Option.map_eq_some_iff] at hi hi'
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨s, hs, rfl⟩ := hi'
  -- paper: "Write C_j^{δ,×} and C_j^{δ,wst} for the model-defined sets C_{a_j}^{δ,×} and
  -- C_{a_j}^{δ,wst}." These are `𝔄.Ccross a δ`, `𝔄.Cwst a δ` and `𝔄.Ccross s δ`,
  -- `𝔄.Cwst s δ`.
  -- paper: "Only s changes sides between the two lines."
  have hsides : (∀ b, b ≠ s → ∀ δ, b ∈ 𝔄.side a δ ↔ b ∈ 𝔄.side s δ) ∧
      s ∈ 𝔄.side a .above ∧ s ∈ 𝔄.side s .below :=
    Lax238815Proofs.ModelGluing.step2 𝔄 as hsorted hall i a s ha hs
  -- paper: "The element s is the S₂-successor of aᵢ in 𝔄."
  have hS : 𝔄.str.ord (.succ 2) a s :=
    Lax238815Proofs.ModelGluing.step3 𝔄 as hsorted hall i a s ha hs
  -- paper: "Both lines contain these elements and inherit their S₂-edge, giving (G1)."
  have hG1 := Lax238815Proofs.ModelGluing.step4 𝔄 a s hS
  -- paper: "For both η ∈ {min, max} and any finite ordered set X, η(X) = η(η(X)) and
  -- η(X ∪ {s}) = η(η(X) ∪ {s})." The second identity:
  have hid : ∀ η X, extremal (𝔄.str.ord (.le 1)) (m + 1) η (X ∪ {s}) =
      extremal (𝔄.str.ord (.le 1)) (m + 1) η
        (extremal (𝔄.str.ord (.le 1)) (m + 1) η X ∪ {s}) := fun η X =>
    Lax238815Proofs.ModelGluing.step5 (𝔄.str.ord (.le 1))
      (𝔄.ordered.1 1 (Or.inl rfl)) (m + 1) η X s
  -- paper: "For both η ∈ {min, max} and any finite ordered set X, η(X) = η(η(X)) and
  -- η(X ∪ {s}) = η(η(X) ∪ {s})." The first identity:
  have hid₀ : ∀ η X, extremal (𝔄.str.ord (.le 1)) (m + 1) η X =
      extremal (𝔄.str.ord (.le 1)) (m + 1) η
        (extremal (𝔄.str.ord (.le 1)) (m + 1) η X) := fun η X =>
    Lax238815Proofs.ModelGluing.extremal_idem (𝔄.str.ord (.le 1)) (m + 1) η X
  -- paper: "On both sides of the two lines, the second identity for the 1-type of s and
  -- the first for all other 1-types give (G4)."
  -- not in the paper: why the first identity serves the other 1-types; for a 1-type α
  -- other than that of s, the set T_{i,α} is empty and, as only s changes sides, both
  -- equations read η(X) = η(η(X))
  have hG4 := Lax238815Proofs.ModelGluing.step6 𝔄 a s hsides hid hid₀
  -- paper: "Deleting s preserves every other extremal element, while adding it cannot make
  -- a non-extremal element extremal."
  have hext := Lax238815Proofs.ModelGluing.step7 (𝔄.str.ord (.le 1)) (m + 1) s
  -- the first inclusion of (G3): Pᵢ^↑ ∖ {s} ⊆ Pᵢ₊₁^↑
  have hG3a : (𝔄.lineOf a).above \ {(𝔄.lineOf s).a} ⊆ (𝔄.lineOf s).above := by
    -- paper: "Consider b ∈ Pᵢ^↑ ∖ {s}."
    intro b hb
    -- paper: "If it is extremal, it remains so in λᵢ₊₁."
    have h1 : b ∈ 𝔄.Ball a → b ∈ 𝔄.Ball s :=
      Lax238815Proofs.ModelGluing.step8 𝔄 a s hsides hext.1 b hb
    -- paper: "Now, if b is a witness of aᵢ or of an element of Cᵢ^{↑,×}, it lies in Bᵢ₊₁
    -- or Cᵢ₊₁^{↑,wst}."
    have h2 : (b ∈ 𝔄.wst a ∨ ∃ c ∈ 𝔄.Ccross a .above, b ∈ 𝔄.wst c) →
        b ∈ 𝔄.Ball s ∨ b ∈ 𝔄.Cwst s .above :=
      Lax238815Proofs.ModelGluing.step9 𝔄 a s hsides b hb
    -- paper: "Lastly, if b ∈ Cᵢ^{↓,×}, its non-extremal witness below the first line
    -- remains non-extremal below the second, so b ∈ Cᵢ₊₁^{↓,×}."
    have h3 : b ∈ 𝔄.Ccross a .below → b ∈ 𝔄.Ccross s .below :=
      Lax238815Proofs.ModelGluing.step10 𝔄 a s hsides hext.2 b hb
    -- paper: "These cases exhaust Pᵢ^↑ ∖ {s} and prove the first inclusion in (G3)."
    have hcases : b ∈ 𝔄.Ball a ∨ (b ∈ 𝔄.wst a ∨ ∃ c ∈ 𝔄.Ccross a .above, b ∈ 𝔄.wst c) ∨
        b ∈ 𝔄.Ccross a .below :=
      Lax238815Proofs.ModelGluing.step11 𝔄 a s hS b hb
    have hbP : b ∈ 𝔄.P s := by
      rcases hcases with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h1 h)))))
      · rcases h2 h with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.above, Or.inr h'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.below, Or.inl (h3 h)⟩))))
    -- b is above the second line: it is above the first, differs from s, and only s
    -- changes sides
    have hbs : b ∈ 𝔄.side s .above := (hsides.1 b hb.2 .above).1 hb.1.2.2
    exact ⟨hbP, ((𝔄.ordered.1 2 (Or.inr (Or.inl rfl))).total s b).resolve_right hbs, hbs⟩
  -- the second inclusion of (G3): Pᵢ₊₁^↓ ∖ {s} ⊆ Pᵢ^↓
  have hG3b : (𝔄.lineOf s).below \ {(𝔄.lineOf s).a} ⊆ (𝔄.lineOf a).below := by
    -- paper: "Conversely, let b ∈ Pᵢ₊₁^↓ ∖ {s}."
    intro b hb
    -- b is below the first line: it is below the second, differs from s, and only s
    -- changes sides
    have hba : b ∈ 𝔄.side a .below := (hsides.1 b hb.2 .below).2 hb.1.2
    -- paper: "An extremal element stays extremal when s is removed."
    have h1 : b ∈ 𝔄.Ball s → b ∈ 𝔄.Ball a :=
      Lax238815Proofs.ModelGluing.step12 𝔄 a s hsides hext.1 b hb
    -- paper: "Now, if b is a witness of s or of an element of Cᵢ₊₁^{↓,×}, it lies in Bᵢ
    -- or Cᵢ^{↓,wst}."
    have h2 : (b ∈ 𝔄.wst s ∨ ∃ c ∈ 𝔄.Ccross s .below, b ∈ 𝔄.wst c) →
        b ∈ 𝔄.Ball a ∨ b ∈ 𝔄.Cwst a .below :=
      Lax238815Proofs.ModelGluing.step13 𝔄 a s hsides b hb
    -- paper: "And again, if b ∈ Cᵢ₊₁^{↑,×}, its non-extremal witness above the line of
    -- λᵢ₊₁ remains non-extremal above the line of λᵢ."
    have h3w : b ∈ 𝔄.Ccross s .above →
        (𝔄.wst b ∩ (𝔄.side a .above \ 𝔄.Ball a)).Nonempty :=
      Lax238815Proofs.ModelGluing.step14 𝔄 a s hsides hext.2 b
    -- paper: "Thus, b ∈ Cᵢ^{↑,×}."
    have h3 : b ∈ 𝔄.Ccross s .above → b ∈ 𝔄.Ccross a .above := fun h => ⟨hba, h3w h⟩
    -- paper: "Finally, by definition, aᵢ ∈ Pᵢ."
    have h4 : a ∈ 𝔄.P a := Or.inl rfl
    -- paper: "These cases exhaust Pᵢ₊₁^↓ ∖ {s} and prove the second inclusion."
    -- not in the paper: why the cases are exhaustive; of the other parts of Pᵢ₊₁, the
    -- S₂-successor of s, Cᵢ₊₁^{↓,×} and Cᵢ₊₁^{↑,wst} lie above the line of s
    have hcases : b ∈ 𝔄.Ball s ∨ (b ∈ 𝔄.wst s ∨ ∃ c ∈ 𝔄.Ccross s .below, b ∈ 𝔄.wst c) ∨
        b ∈ 𝔄.Ccross s .above ∨ b = a :=
      Lax238815Proofs.ModelGluing.cases_below 𝔄 a s hS b hb
    -- the second inclusion: in each case b ∈ Pᵢ
    have hbP : b ∈ 𝔄.P a := by
      rcases hcases with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h1 h)))))
      · rcases h2 h with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.below, Or.inr h'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.above, Or.inl (h3 h)⟩))))
      · exact h ▸ h4
    exact ⟨hbP, hba⟩
  -- paper: "Both lines are induced substructures of 𝔄, so they agree on their common
  -- domain."
  have hG2s : SameOn (scott χ χs) ((𝔄.lineOf a).dom ∩ (𝔄.lineOf s).dom)
      (𝔄.lineOf a).str (𝔄.lineOf s).str :=
    ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩
  -- paper: "For b ∈ Pᵢ ∩ Pᵢ₊₁, both wst^{λᵢ}(b) ∩ Pᵢ₊₁ and wst^{λᵢ₊₁}(b) ∩ Pᵢ equal
  -- wst^𝔄(b) ∩ Pᵢ ∩ Pᵢ₊₁."
  have hw : ∀ b ∈ (𝔄.lineOf a).dom ∩ (𝔄.lineOf s).dom,
      (𝔄.lineOf a).wst b ∩ (𝔄.lineOf s).dom = 𝔄.wst b ∩ 𝔄.P a ∩ 𝔄.P s ∧
        (𝔄.lineOf s).wst b ∩ (𝔄.lineOf a).dom = 𝔄.wst b ∩ 𝔄.P a ∩ 𝔄.P s :=
    fun b _ => ⟨rfl, Set.inter_right_comm (𝔄.wst b) (𝔄.P s) (𝔄.P a)⟩
  -- paper: "This proves (G2)."
  have hG2 : SameOn (scott χ χs) ((𝔄.lineOf a).dom ∩ (𝔄.lineOf s).dom)
        (𝔄.lineOf a).str (𝔄.lineOf s).str ∧
      ∀ b ∈ (𝔄.lineOf a).dom ∩ (𝔄.lineOf s).dom,
        (𝔄.lineOf a).wst b ∩ (𝔄.lineOf s).dom = (𝔄.lineOf s).wst b ∩ (𝔄.lineOf a).dom :=
    ⟨hG2s, fun b hb => (hw b hb).1.trans (hw b hb).2.symm⟩
  exact
    { G1_mem := hG1.1
      G1_succ := hG1.2
      G2_same := hG2.1
      G2_wst := hG2.2
      G3_above := hG3a
      G3_below := hG3b
      G4_below := hG4.1
      G4_above := hG4.2 }

end Lax238815Proofs
