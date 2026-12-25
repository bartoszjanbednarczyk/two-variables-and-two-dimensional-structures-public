import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Lax238815.ModelLine
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.LineFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The line of an element is a processing line

For a finite model `𝔄` of a sentence in Scott normal form, with its fixed witnessing sets, and
an element `a`, the structure `pl^𝔄(a)` is a processing line. The paper checks the three
conditions in turn. (L1) holds because the types, the orders and the `S₂`-edges of the line are
those of `𝔄`. For (L2), the `m + 1` extrema of every `1`-type on either side of the line of `a`
belong to `P_a`, so they are still the extrema after the restriction to `P_a`. For (L3), all
witnesses of `a` belong to `P_a`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.ProcessingLine
open Lax238815.LinesOfModel

/-- For a transitive and irreflexive relation `lt` on a finite set of names: if all elements
of `X` with fewer than `k` elements of `X` before them belong to `P`, then these are the
elements of `X ∩ P` with fewer than `k` elements of `X ∩ P` before them. -/
theorem ModelLine.restrict_before {U : Type} [Finite U] (lt : U → U → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ a, ¬ lt a a) (k : ℕ)
    (X P : Set U) (hP : {b | b ∈ X ∧ {c | c ∈ X ∧ lt c b}.ncard < k} ⊆ P) :
    {b | b ∈ X ∩ P ∧ {c | c ∈ X ∩ P ∧ lt c b}.ncard < k} =
      {b | b ∈ X ∧ {c | c ∈ X ∧ lt c b}.ncard < k} := by
  have hsub : ∀ b, {c | c ∈ X ∩ P ∧ lt c b} ⊆ {c | c ∈ X ∧ lt c b} :=
    fun b c hc => ⟨hc.1.1, hc.2⟩
  ext b
  constructor
  · rintro ⟨⟨hbX, -⟩, hcard⟩
    refine ⟨hbX, ?_⟩
    by_contra hk
    -- some element of `X` before `b` is outside `P`; take a first such element `d`
    have hlt : {c | c ∈ X ∩ P ∧ lt c b}.ncard < {c | c ∈ X ∧ lt c b}.ncard :=
      lt_of_lt_of_le hcard (not_lt.mp hk)
    obtain ⟨e, heT, heT'⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    have : IsTrans U lt := ⟨htrans⟩
    have : Std.Irrefl lt := ⟨hirr⟩
    have hwf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl lt
    obtain ⟨d, ⟨hdT, hdT'⟩, hmin⟩ := hwf.has_min
      {c | c ∈ {c | c ∈ X ∧ lt c b} ∧ c ∉ {c | c ∈ X ∩ P ∧ lt c b}} ⟨e, heT, heT'⟩
    -- `d` is outside `P`, so at least `k` elements of `X` lie before `d`
    have hdP : d ∉ P := fun hd => hdT' ⟨⟨hdT.1, hd⟩, hdT.2⟩
    have hdk : ¬ {c | c ∈ X ∧ lt c d}.ncard < k := fun h => hdP (hP ⟨hdT.1, h⟩)
    -- all of them lie in `P`, since `d` is the first one outside, and before `b`
    have hdsub : {c | c ∈ X ∧ lt c d} ⊆ {c | c ∈ X ∩ P ∧ lt c b} := by
      intro c hc
      have hcb : lt c b := htrans c d b hc.2 hdT.2
      by_contra hcT'
      exact hmin c ⟨⟨hc.1, hcb⟩, hcT'⟩ hc.2
    exact hdk (lt_of_le_of_lt (Set.ncard_le_ncard hdsub (Set.toFinite _)) hcard)
  · rintro ⟨hbX, hcard⟩
    exact ⟨⟨hbX, hP ⟨hbX, hcard⟩⟩,
      lt_of_le_of_lt (Set.ncard_le_ncard (hsub b) (Set.toFinite _)) hcard⟩

/-- Paper: "Note that `P^δ = P ∩ A_a^δ`."

The part of the line of `a` on the side `δ` consists of the elements of `P_a` that lie on the
side `δ` of the line of `a` in the model.

Paper uses: none -/
theorem ModelLine.step1 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a : A) (δ : Side) :
    (𝔄.lineOf a).side δ = 𝔄.P a ∩ 𝔄.side a δ := by
  have hlin : IsLinOrd (𝔄.str.ord (.le 2)) :=
    𝔄.ordered.1 2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  cases δ
  · rfl
  · ext b
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hlin.total a b).resolve_right h.2, h.2⟩⟩

/-- Paper: "All types and orders of `λ` are inherited from `𝔄`,"

On the line of `a`, the relations `⪯₁` and `⪯₂` are linear orders, the formula `χ` holds at
every element taken twice, and it holds at every pair of distinct elements: the line has the
relations of the model, which is ordered and satisfies `∀x∀y χ`. This is the part of (L1) that
the paper concludes from the inheritance in "This establishes (L1)".

Paper uses: none -/
theorem ModelLine.step2 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a : A) :
    IsLinOrdOn (𝔄.lineOf a).dom ((𝔄.lineOf a).str.ord (.le 1)) ∧
      IsLinOrdOn (𝔄.lineOf a).dom ((𝔄.lineOf a).str.ord (.le 2)) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, (𝔄.lineOf a).str.Sat (asg b b) χ) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, ∀ c ∈ (𝔄.lineOf a).dom, b ≠ c →
        (𝔄.lineOf a).str.Sat (asg b c) χ) := by
  have hlin₁ : IsLinOrd (𝔄.str.ord (.le 1)) := 𝔄.ordered.1 1 (Set.mem_insert _ _)
  have hlin₂ : IsLinOrd (𝔄.str.ord (.le 2)) :=
    𝔄.ordered.1 2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hχ : ∀ b c : A, 𝔄.str.Sat (asg b c) χ := by
    intro b c
    have h := (𝔄.models (asg b c)).1 b c
    rw [FormulaFacts.update_update] at h
    exact h
  exact ⟨⟨fun b _ => hlin₁.refl b, fun b _ c _ => hlin₁.antisymm b c,
      fun b _ c _ d _ => hlin₁.trans b c d, fun b _ c _ => hlin₁.total b c⟩,
    ⟨fun b _ => hlin₂.refl b, fun b _ c _ => hlin₂.antisymm b c,
      fun b _ c _ d _ => hlin₂.trans b c d, fun b _ c _ => hlin₂.total b c⟩,
    fun b _ => hχ b b, fun b _ c _ _ => hχ b c⟩

/-- Paper: "and every retained `S₂`-edge joins consecutive elements in `𝔄`,"

In the model, every `S₂`-edge points to the immediate successor in the order `⪯₂`.

Paper uses: none -/
theorem ModelLine.step3 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (b c : A) (h : 𝔄.str.ord (.succ 2) b c) :
    succOf (𝔄.str.ord (.le 2)) b c := by
  have h2 : OrdSym.le 2 ∈ O := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  obtain ⟨le, -, hS, hle⟩ :=
    𝔄.ordered.2 2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [hS, hle h2] at h
  exact h

/-- Paper: "Since `B_a^{δ,η}(α) = η(A_a^δ(α))`"

The elements of `1`-type `α` in `B_a^{δ,η}` are the `m + 1` extrema, in the order `⪯₁` of the
model, of the elements of `1`-type `α` on the side `δ` of the line of `a`. In the paper this is
the definition of `B_a^{δ,η}(α)`; here `B_a^{δ,η}` is the union over all `1`-types. Not in the
paper: the extrema taken for another `1`-type have that other type.

Paper uses: none -/
theorem ModelLine.step4 {ν κ : Type} {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ}
    {A : Type} (𝔄 : Model χ χs A) (a : A) (α : Set (Atom ν κ))
    (hα : α ∈ oneTypes O (scott χ χs)) (δ : Side) (η : Extreme) :
    𝔄.ofType α (𝔄.B a δ η) =
      extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ)) := by
  ext b
  constructor
  · rintro ⟨⟨α', -, hb⟩, htp⟩
    have hα' : α' = α := (LineFacts.extremal_subset _ _ _ _ hb).2.symm.trans htp
    rw [hα'] at hb
    exact hb
  · intro hb
    exact ⟨⟨α, hα, hb⟩, (LineFacts.extremal_subset _ _ _ _ hb).2⟩

/-- Paper: "restricting to `P` leaves these `m + 1` extrema unchanged."

For a linear order on a finite set of names, a set `X` and a set `P` that contains the `k`
extrema of `X`: the `k` extrema of `X ∩ P` are the `k` extrema of `X`.

Paper uses: none -/
theorem ModelLine.step5 {U : Type} [Finite U] (le : U → U → Prop) (hle : IsLinOrd le) (k : ℕ)
    (η : Extreme) (X P : Set U) (hP : extremal le k η X ⊆ P) :
    extremal le k η (X ∩ P) = extremal le k η X := by
  cases η
  · exact ModelLine.restrict_before (fun c b => strict le c b)
      (fun _ _ _ h₁ h₂ => FormulaFacts.strict_trans hle h₁ h₂) (fun _ h => h.2 h.1) k X P hP
  · exact ModelLine.restrict_before (fun c b => strict le b c)
      (fun _ _ _ h₁ h₂ => FormulaFacts.strict_trans hle h₂ h₁) (fun _ h => h.2 h.1) k X P hP

/--
---
conclusion: Lax238815.ModelLine.model_line
---
The three conditions are checked in turn. (L1): the types and orders of the line are those of
the model, and its `S₂`-edges join consecutive elements of the model. (L2): the `m + 1` extrema
of every `1`-type on either side of the line of `a` lie in `P_a`, so restricting to `P_a` does
not change them. (L3): the witnesses of `a` all lie in `P_a`.
-/
theorem ModelLine {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (_hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (a : A) :
    IsProcessingLine χ χs (𝔄.lineOf a) := by
  -- paper: "Fix `a` and put `λ := pl^𝔄(a)` and `P := P_a`."
  -- (`λ` is `𝔄.lineOf a`, and `P` is its domain `𝔄.P a`)
  -- not in the paper: `λ` carries the data of a processing line: its domain is finite, as `A`
  -- is; it contains `a` and the sets `B_a^{δ,η}`, by the definition of `P_a`; the recorded
  -- witnesses of `b` are the witnesses of `b` that lie in `P_a`, so they differ from `b` and
  -- there are at most `m` of them
  have hfin : (𝔄.lineOf a).dom.Finite := Set.toFinite _
  have ha : (𝔄.lineOf a).a ∈ (𝔄.lineOf a).dom := Or.inl rfl
  have hBsub : ∀ δ η, (𝔄.lineOf a).B δ η ⊆ (𝔄.lineOf a).dom :=
    fun δ η _ hb => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨δ, η, hb⟩))))
  have hwsub : ∀ b ∈ (𝔄.lineOf a).dom, (𝔄.lineOf a).wst b ⊆ (𝔄.lineOf a).dom \ {b} :=
    fun b _ w hw => ⟨hw.2, fun hwb => 𝔄.wst_ne b (Set.mem_singleton_iff.mp hwb ▸ hw.1)⟩
  have hwcard : ∀ b ∈ (𝔄.lineOf a).dom, ((𝔄.lineOf a).wst b).ncard ≤ m :=
    fun b _ => (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (𝔄.wst_card b)
  -- paper: "Note that `P^δ = P ∩ A_a^δ`."
  have hside : ∀ δ, (𝔄.lineOf a).side δ = 𝔄.P a ∩ 𝔄.side a δ :=
    Lax238815Proofs.ModelLine.step1 𝔄 a
  -- paper: "All types and orders of `λ` are inherited from `𝔄`,"
  have hinh : IsLinOrdOn (𝔄.lineOf a).dom ((𝔄.lineOf a).str.ord (.le 1)) ∧
      IsLinOrdOn (𝔄.lineOf a).dom ((𝔄.lineOf a).str.ord (.le 2)) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, (𝔄.lineOf a).str.Sat (asg b b) χ) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, ∀ c ∈ (𝔄.lineOf a).dom, b ≠ c →
        (𝔄.lineOf a).str.Sat (asg b c) χ) :=
    Lax238815Proofs.ModelLine.step2 𝔄 a
  -- paper: "and every retained `S₂`-edge joins consecutive elements in `𝔄`,"
  have hS : ∀ b c, 𝔄.str.ord (.succ 2) b c → succOf (𝔄.str.ord (.le 2)) b c :=
    Lax238815Proofs.ModelLine.step3 𝔄
  -- paper: "and hence also in `λ`."
  have hSline : ∀ b ∈ (𝔄.lineOf a).dom, ∀ c ∈ (𝔄.lineOf a).dom,
      (𝔄.lineOf a).str.ord (.succ 2) b c →
      strict ((𝔄.lineOf a).str.ord (.le 2)) b c ∧
        ¬ ∃ d ∈ (𝔄.lineOf a).dom, strict ((𝔄.lineOf a).str.ord (.le 2)) b d ∧
          strict ((𝔄.lineOf a).str.ord (.le 2)) d c :=
    fun b _ c _ h => ⟨(hS b c h).1, fun ⟨d, _, hd⟩ => (hS b c h).2 ⟨d, hd⟩⟩
  -- paper: "This establishes (L1)."
  have hL1 : (IsLinOrdOn (𝔄.lineOf a).dom ((𝔄.lineOf a).str.ord (.le 1)) ∧
      IsLinOrdOn (𝔄.lineOf a).dom ((𝔄.lineOf a).str.ord (.le 2)) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, (𝔄.lineOf a).str.Sat (asg b b) χ) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, ∀ c ∈ (𝔄.lineOf a).dom, b ≠ c →
        (𝔄.lineOf a).str.Sat (asg b c) χ)) ∧
      (∀ b ∈ (𝔄.lineOf a).dom, ∀ c ∈ (𝔄.lineOf a).dom,
        (𝔄.lineOf a).str.ord (.succ 2) b c →
        strict ((𝔄.lineOf a).str.ord (.le 2)) b c ∧
          ¬ ∃ d ∈ (𝔄.lineOf a).dom, strict ((𝔄.lineOf a).str.ord (.le 2)) b d ∧
            strict ((𝔄.lineOf a).str.ord (.le 2)) d c) :=
    ⟨hinh, hSline⟩
  -- paper: "For (L2), fix `α`, `δ` and `η`."
  have hL2 : ∀ α ∈ oneTypes O (scott χ χs), ∀ δ η,
      (𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).B δ η) =
        (𝔄.lineOf a).extreme (m + 1) η
          ((𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).side δ)) := by
    intro α hα δ η
    -- paper: "Since `B_a^{δ,η}(α) = η(A_a^δ(α))`"
    have hB : 𝔄.ofType α (𝔄.B a δ η) =
        extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ)) :=
      Lax238815Proofs.ModelLine.step4 𝔄 a α hα δ η
    -- paper: "lies in `P`,"
    have hBP : extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ)) ⊆ 𝔄.P a :=
      fun _ hb => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨δ, η, α, hα, hb⟩))))
    -- paper: "restricting to `P` leaves these `m + 1` extrema unchanged."
    have hres : extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ) ∩ 𝔄.P a) =
        extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ)) :=
      Lax238815Proofs.ModelLine.step5 (𝔄.str.ord (.le 1)) (𝔄.ordered.1 1 (Set.mem_insert _ _))
        (m + 1) η (𝔄.ofType α (𝔄.side a δ)) (𝔄.P a) hBP
    -- the elements of `1`-type `α` in `P^δ = P ∩ A_a^δ` are the elements of `A_a^δ(α)` in `P`
    have hPδ : (𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).side δ) =
        𝔄.ofType α (𝔄.side a δ) ∩ 𝔄.P a := by
      rw [hside δ]
      exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩
    -- paper: "Hence `η(P^δ(α)) = B_a^{δ,η}(α)`."
    calc (𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).B δ η)
        = 𝔄.ofType α (𝔄.B a δ η) := rfl
      _ = extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ)) := hB
      _ = extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ) ∩ 𝔄.P a) :=
        hres.symm
      _ = (𝔄.lineOf a).extreme (m + 1) η
          ((𝔄.lineOf a).ofType (scott χ χs) α ((𝔄.lineOf a).side δ)) := by
        rw [hPδ]
        rfl
  -- paper: "Finally, for (L3), `wst^λ(a) = wst^𝔄(a)`,"
  have hwst : (𝔄.lineOf a).wst (𝔄.lineOf a).a = 𝔄.wst a :=
    Set.inter_eq_left.mpr fun _ hw => Or.inr (Or.inr (Or.inr (Or.inl hw)))
  -- paper: "and the underlying structure of `λ` is `𝔄 ↾ P`."
  have hstr : (𝔄.lineOf a).str = 𝔄.str := rfl
  -- paper: "As the `χ_t` are quantifier-free, these witnesses still serve all demands
  -- of `a`."
  -- the line carries the structure of `𝔄` itself, so `χ_t` is evaluated at `(a, w)` as in `𝔄`;
  -- quantifier-freeness is what makes this the truth in `𝔄 ↾ P`
  have hL3 : ∀ t : Fin m, ∃ w ∈ (𝔄.lineOf a).wst (𝔄.lineOf a).a,
      (𝔄.lineOf a).str.Sat (asg (𝔄.lineOf a).a w) (χs t) := by
    intro t
    rw [hwst, hstr]
    exact 𝔄.wst_serves a t
  exact
    { finite := hfin
      a_mem := ha
      B_sub := hBsub
      wst_sub := hwsub
      wst_card := hwcard
      L1_le₁ := hL1.1.1
      L1_le₂ := hL1.1.2.1
      L1_one := hL1.1.2.2.1
      L1_two := hL1.1.2.2.2
      L1_succ := hL1.2
      L2 := hL2
      L3 := hL3 }

end Lax238815Proofs
