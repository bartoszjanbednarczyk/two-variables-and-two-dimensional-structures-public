import Lax238815.SatImpliesLines
import Lax238815.SmallLines
import Lax238815.ModelLine
import Lax238815.ModelGluing
import Mathlib.Tactic
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.LineFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# A finite model yields a sequence of small processing lines

A sentence `φ` of `FO²[{⪯₁, ⪯₂, S₂}]` in Scott normal form that has a finite model has a
sequence of processing lines, each with at most `L` elements named in `{1, …, 2L}`, that
satisfies the gluing rules. The paper's proof takes a model all of whose lines have at most `L`
elements, lists its elements upwards and takes their lines: these are processing lines that
satisfy the gluing rules. It then renames the elements line by line by numbers up to `2L`, so
that the renaming is injective on every two consecutive lines, and hence preserves the rules.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.ProcessingLine Lax238815.LinesOfModel
open Lax238815.GluingRules Lax238815.LineBound Lax238815.Types

/-- The line `ℓ` with every element `b` renamed to the number `ρ b`, for a map `ρ` that is
injective on the domain of `ℓ`. A number `n` is read as the element `b` of the line with
`ρ b = n`: the relations hold of numbers if they hold in `ℓ` of the elements that they name,
and the recorded witnesses of `ρ b` are the names of those of `b`. Numbers that name no element
of the line are outside its domain, and are read as an arbitrary element. -/
noncomputable def SatImpliesLines.rename {ν κ A : Type} [Nonempty A] (ρ : A → ℕ)
    (ℓ : Line ν κ A) : Line ν κ ℕ where
  str :=
    { rel := fun P ns => ℓ.str.rel P (ns.map (Function.invFunOn ρ ℓ.dom))
      const := fun c => ρ (ℓ.str.const c)
      ord := fun o n n' =>
        ℓ.str.ord o (Function.invFunOn ρ ℓ.dom n) (Function.invFunOn ρ ℓ.dom n') }
  dom := ρ '' ℓ.dom
  a := ρ ℓ.a
  B := fun δ η => ρ '' ℓ.B δ η
  wst := fun n => ρ '' ℓ.wst (Function.invFunOn ρ ℓ.dom n)

/-- The name of an element of the line is read back as that element. -/
theorem SatImpliesLines.inv_apply {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) {b : A} (hb : b ∈ ℓ.dom) :
    Function.invFunOn ρ ℓ.dom (ρ b) = b :=
  hρ.leftInvOn_invFunOn hb

/-- A distinguished symbol holds of two names in the renamed line if and only if it holds of the
elements that they name. -/
theorem SatImpliesLines.rename_ord {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (o : OrdSym) {b c : A} (hb : b ∈ ℓ.dom) (hc : c ∈ ℓ.dom) :
    (SatImpliesLines.rename ρ ℓ).str.ord o (ρ b) (ρ c) ↔ ℓ.str.ord o b c := by
  show ℓ.str.ord o (Function.invFunOn ρ ℓ.dom (ρ b)) (Function.invFunOn ρ ℓ.dom (ρ c)) ↔ _
  rw [SatImpliesLines.inv_apply hρ hb, SatImpliesLines.inv_apply hρ hc]

/-- The strict part of an order of the renamed line. -/
theorem SatImpliesLines.rename_strict {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (o : OrdSym) {b c : A} (hb : b ∈ ℓ.dom) (hc : c ∈ ℓ.dom) :
    strict ((SatImpliesLines.rename ρ ℓ).str.ord o) (ρ b) (ρ c) ↔ strict (ℓ.str.ord o) b c :=
  and_congr (SatImpliesLines.rename_ord hρ o hb hc)
    (not_congr (SatImpliesLines.rename_ord hρ o hc hb))

/-- The recorded witnesses of the name of `b` are the names of the recorded witnesses of `b`. -/
theorem SatImpliesLines.rename_wst {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) {b : A} (hb : b ∈ ℓ.dom) :
    (SatImpliesLines.rename ρ ℓ).wst (ρ b) = ρ '' ℓ.wst b := by
  show ρ '' ℓ.wst (Function.invFunOn ρ ℓ.dom (ρ b)) = _
  rw [SatImpliesLines.inv_apply hρ hb]

/-- The elements below the renamed line are the names of the elements below the line. -/
theorem SatImpliesLines.rename_below {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (ha : ℓ.a ∈ ℓ.dom) :
    (SatImpliesLines.rename ρ ℓ).below = ρ '' ℓ.below := by
  ext n
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, h⟩
    exact ⟨b, ⟨hb, (SatImpliesLines.rename_ord hρ _ hb ha).1 h⟩, rfl⟩
  · rintro ⟨b, ⟨hb, h⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, (SatImpliesLines.rename_ord hρ _ hb ha).2 h⟩

/-- The elements above the renamed line are the names of the elements above the line. -/
theorem SatImpliesLines.rename_above {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (ha : ℓ.a ∈ ℓ.dom) :
    (SatImpliesLines.rename ρ ℓ).above = ρ '' ℓ.above := by
  ext n
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, h⟩
    exact ⟨b, ⟨hb, (SatImpliesLines.rename_strict hρ _ ha hb).1 h⟩, rfl⟩
  · rintro ⟨b, ⟨hb, h⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, (SatImpliesLines.rename_strict hρ _ ha hb).2 h⟩

/-- The assignment of two names is the renaming of the assignment of the two elements. -/
theorem SatImpliesLines.asg_rename {A : Type} (ρ : A → ℕ) (b c : A) :
    asg (ρ b) (ρ c) = fun v => ρ (asg b c v) := by
  funext v
  cases v <;> rfl

/-- The value of a variable in the renamed line is the name of its value in the line. -/
theorem SatImpliesLines.rename_val {ν κ A : Type} [Nonempty A] (ρ : A → ℕ) (ℓ : Line ν κ A)
    (h : Var → A) (t : Term κ) (ht : ∀ c, c ∉ t.consts) :
    (SatImpliesLines.rename ρ ℓ).str.val (fun v => ρ (h v)) t = ρ (ℓ.str.val h t) := by
  cases t with
  | var v => rfl
  | const c => exact absurd rfl (ht c)

/-- The value of a variable under an assignment into the line belongs to the line. -/
theorem SatImpliesLines.val_mem {ν κ A : Type} (ℓ : Line ν κ A) (h : Var → A)
    (hh : ∀ v, h v ∈ ℓ.dom) (t : Term κ) (ht : ∀ c, c ∉ t.consts) :
    ℓ.str.val h t ∈ ℓ.dom := by
  cases t with
  | var v => exact hh v
  | const c => exact absurd rfl (ht c)

/-- An atom without constants holds of names in the renamed line if and only if it holds in the
line of the elements that they name. -/
theorem SatImpliesLines.rename_holdsAtom {ν κ A : Type} [Nonempty A] {ρ : A → ℕ}
    {ℓ : Line ν κ A} (hρ : Set.InjOn ρ ℓ.dom) (h : Var → A) (hh : ∀ v, h v ∈ ℓ.dom)
    (α : Atom ν κ) (hα : ∀ c, c ∉ α.consts) :
    (SatImpliesLines.rename ρ ℓ).str.HoldsAtom (fun v => ρ (h v)) α ↔ ℓ.str.HoldsAtom h α := by
  have hterm : ∀ t ∈ α.terms, ∀ c, c ∉ t.consts := fun t ht c hc => hα c ⟨t, ht, hc⟩
  cases α with
  | eq s t =>
    have hs := hterm s (by simp [Atom.terms])
    have ht := hterm t (by simp [Atom.terms])
    show (SatImpliesLines.rename ρ ℓ).str.val _ s = (SatImpliesLines.rename ρ ℓ).str.val _ t ↔
      ℓ.str.val h s = ℓ.str.val h t
    rw [SatImpliesLines.rename_val ρ ℓ h s hs, SatImpliesLines.rename_val ρ ℓ h t ht]
    exact hρ.eq_iff (SatImpliesLines.val_mem ℓ h hh s hs) (SatImpliesLines.val_mem ℓ h hh t ht)
  | ord o s t =>
    have hs := hterm s (by simp [Atom.terms])
    have ht := hterm t (by simp [Atom.terms])
    show (SatImpliesLines.rename ρ ℓ).str.ord o ((SatImpliesLines.rename ρ ℓ).str.val _ s)
      ((SatImpliesLines.rename ρ ℓ).str.val _ t) ↔ ℓ.str.ord o (ℓ.str.val h s) (ℓ.str.val h t)
    rw [SatImpliesLines.rename_val ρ ℓ h s hs, SatImpliesLines.rename_val ρ ℓ h t ht]
    exact SatImpliesLines.rename_ord hρ o (SatImpliesLines.val_mem ℓ h hh s hs)
      (SatImpliesLines.val_mem ℓ h hh t ht)
  | rel P ts =>
    have hmap : (ts.map ((SatImpliesLines.rename ρ ℓ).str.val fun v => ρ (h v))).map
        (Function.invFunOn ρ ℓ.dom) = ts.map (ℓ.str.val h) := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have ht' := hterm t ht
      show Function.invFunOn ρ ℓ.dom ((SatImpliesLines.rename ρ ℓ).str.val _ t) = _
      rw [SatImpliesLines.rename_val ρ ℓ h t ht']
      exact SatImpliesLines.inv_apply hρ (SatImpliesLines.val_mem ℓ h hh t ht')
    show ℓ.str.rel P ((ts.map ((SatImpliesLines.rename ρ ℓ).str.val fun v => ρ (h v))).map
      (Function.invFunOn ρ ℓ.dom)) ↔ ℓ.str.rel P (ts.map (ℓ.str.val h))
    rw [hmap]

/-- A quantifier-free formula without constants holds of names in the renamed line if and only if
it holds in the line of the elements that they name. -/
theorem SatImpliesLines.rename_sat {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (h : Var → A) (hh : ∀ v, h v ∈ ℓ.dom) (ψ : Formula ν κ)
    (hqf : ψ.QuantifierFree) (hc : ∀ α ∈ ψ.atoms, ∀ c, c ∉ α.consts) :
    (SatImpliesLines.rename ρ ℓ).str.Sat (fun v => ρ (h v)) ψ ↔ ℓ.str.Sat h ψ := by
  induction ψ with
  | verum => exact Iff.rfl
  | atom a => exact SatImpliesLines.rename_holdsAtom hρ h hh a (hc a rfl)
  | neg φ ih => exact not_congr (ih hqf hc)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ hqf.1 fun α hα => hc α (Or.inl hα))
      (ih₂ hqf.2 fun α hα => hc α (Or.inr hα))
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ hqf.1 fun α hα => hc α (Or.inl hα))
      (ih₂ hqf.2 fun α hα => hc α (Or.inr hα))
  | ex v φ _ => exact hqf.elim
  | all v φ _ => exact hqf.elim
  | exGe n v φ _ => exact hqf.elim

/-- The `1`-type of a name in the renamed line is the `1`-type in the line of the element that
it names, over a signature without constants. -/
theorem SatImpliesLines.rename_tp1 {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (φ : Formula ν κ) (hφc : φ.consts = ∅) (hρ : Set.InjOn ρ ℓ.dom) {b : A} (hb : b ∈ ℓ.dom) :
    tp1 O φ (SatImpliesLines.rename ρ ℓ).str (ρ b) = tp1 O φ ℓ.str b := by
  ext α
  refine and_congr_right fun hα => ?_
  rw [SatImpliesLines.asg_rename]
  refine SatImpliesLines.rename_holdsAtom hρ (asg b b) (fun v => by cases v <;> exact hb) α ?_
  intro c hc
  have hc' : c ∈ φ.consts := hα.2.1 hc
  rw [hφc] at hc'
  exact hc'

/-- The elements of a `1`-type among the names of `X` are the names of the elements of that
`1`-type in `X`. -/
theorem SatImpliesLines.rename_ofType {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (φ : Formula ν κ) (hφc : φ.consts = ∅) (hρ : Set.InjOn ρ ℓ.dom) (α : Set (Atom ν κ))
    {X : Set A} (hX : X ⊆ ℓ.dom) :
    (SatImpliesLines.rename ρ ℓ).ofType φ α (ρ '' X) = ρ '' ℓ.ofType φ α X := by
  ext n
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, h⟩
    rw [SatImpliesLines.rename_tp1 φ hφc hρ (hX hb)] at h
    exact ⟨b, ⟨hb, h⟩, rfl⟩
  · rintro ⟨b, ⟨hb, h⟩, rfl⟩
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    rw [SatImpliesLines.rename_tp1 φ hφc hρ (hX hb)]
    exact h

/-- The extremal elements among the names of `X` are the names of the extremal elements
of `X`. -/
theorem SatImpliesLines.rename_extreme {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (k : ℕ) (η : Extreme) {X : Set A} (hX : X ⊆ ℓ.dom) :
    (SatImpliesLines.rename ρ ℓ).extreme k η (ρ '' X) = ρ '' ℓ.extreme k η X := by
  have hleft : ∀ b ∈ X, {c | c ∈ ρ '' X ∧
      strict ((SatImpliesLines.rename ρ ℓ).str.ord (.le 1)) c (ρ b)}.ncard =
      {c | c ∈ X ∧ strict (ℓ.str.ord (.le 1)) c b}.ncard := by
    intro b hb
    have himg : {c | c ∈ ρ '' X ∧
        strict ((SatImpliesLines.rename ρ ℓ).str.ord (.le 1)) c (ρ b)} =
        ρ '' {c | c ∈ X ∧ strict (ℓ.str.ord (.le 1)) c b} := by
      ext n
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, h⟩
        exact ⟨c, ⟨hc, (SatImpliesLines.rename_strict hρ _ (hX hc) (hX hb)).1 h⟩, rfl⟩
      · rintro ⟨c, ⟨hc, h⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, (SatImpliesLines.rename_strict hρ _ (hX hc) (hX hb)).2 h⟩
    rw [himg]
    exact (hρ.mono fun c hc => hX hc.1).ncard_image
  have hright : ∀ b ∈ X, {c | c ∈ ρ '' X ∧
      strict ((SatImpliesLines.rename ρ ℓ).str.ord (.le 1)) (ρ b) c}.ncard =
      {c | c ∈ X ∧ strict (ℓ.str.ord (.le 1)) b c}.ncard := by
    intro b hb
    have himg : {c | c ∈ ρ '' X ∧
        strict ((SatImpliesLines.rename ρ ℓ).str.ord (.le 1)) (ρ b) c} =
        ρ '' {c | c ∈ X ∧ strict (ℓ.str.ord (.le 1)) b c} := by
      ext n
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, h⟩
        exact ⟨c, ⟨hc, (SatImpliesLines.rename_strict hρ _ (hX hb) (hX hc)).1 h⟩, rfl⟩
      · rintro ⟨c, ⟨hc, h⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, (SatImpliesLines.rename_strict hρ _ (hX hb) (hX hc)).2 h⟩
    rw [himg]
    exact (hρ.mono fun c hc => hX hc.1).ncard_image
  ext n
  cases η with
  | min =>
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h⟩
      exact ⟨b, ⟨hb, (hleft b hb) ▸ h⟩, rfl⟩
    · rintro ⟨b, ⟨hb, h⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, (hleft b hb).symm ▸ h⟩
  | max =>
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h⟩
      exact ⟨b, ⟨hb, (hright b hb) ▸ h⟩, rfl⟩
    · rintro ⟨b, ⟨hb, h⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, (hright b hb).symm ▸ h⟩

/-- The atoms of the conjuncts of a sentence in Scott normal form have no constants. -/
theorem SatImpliesLines.conjuncts_consts {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) :
    (scott χ χs).consts = ∅ ∧ (∀ α ∈ χ.atoms, ∀ c, c ∉ α.consts) ∧
      ∀ t, ∀ α ∈ (χs t).atoms, ∀ c, c ∉ α.consts := by
  have hc : (scott χ χs).consts = ∅ := hφ.2.2.2.1
  have hno : ∀ α ∈ (scott χ χs).atoms, ∀ c, c ∉ α.consts := by
    intro α hα c hcα
    have hmem : c ∈ (scott χ χs).consts := ⟨α, hα, hcα⟩
    rw [hc] at hmem
    exact hmem
  refine ⟨hc, fun α hα => hno α (Or.inl hα), fun t α hα => hno α (Or.inr ?_)⟩
  refine FormulaFacts.atoms_bigAnd _ _ (List.mem_ofFn.2 ⟨t, rfl⟩) ?_
  exact Or.inr hα

/-- A linear order of a line is a linear order of the renamed line. -/
theorem SatImpliesLines.rename_linOrd {ν κ A : Type} [Nonempty A] {ρ : A → ℕ} {ℓ : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (o : OrdSym) (h : IsLinOrdOn ℓ.dom (ℓ.str.ord o)) :
    IsLinOrdOn (SatImpliesLines.rename ρ ℓ).dom ((SatImpliesLines.rename ρ ℓ).str.ord o) where
  refl := by
    rintro _ ⟨b, hb, rfl⟩
    exact (SatImpliesLines.rename_ord hρ o hb hb).2 (h.refl b hb)
  antisymm := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h₁ h₂
    rw [h.antisymm b hb c hc ((SatImpliesLines.rename_ord hρ o hb hc).1 h₁)
      ((SatImpliesLines.rename_ord hρ o hc hb).1 h₂)]
  trans := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h₁ h₂
    exact (SatImpliesLines.rename_ord hρ o hb hd).2
      (h.trans b hb c hc d hd ((SatImpliesLines.rename_ord hρ o hb hc).1 h₁)
        ((SatImpliesLines.rename_ord hρ o hc hd).1 h₂))
  total := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    exact (h.total b hb c hc).imp (SatImpliesLines.rename_ord hρ o hb hc).2
      (SatImpliesLines.rename_ord hρ o hc hb).2

/-- A processing line renamed by a map that is injective on its domain is a processing line. -/
theorem SatImpliesLines.rename_processingLine {ν κ A : Type} [Nonempty A] {m : ℕ}
    {χ : Formula ν κ} {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) {ρ : A → ℕ}
    {ℓ : Line ν κ A} (hρ : Set.InjOn ρ ℓ.dom) (hℓ : IsProcessingLine χ χs ℓ) :
    IsProcessingLine χ χs (SatImpliesLines.rename ρ ℓ) := by
  obtain ⟨hc, hcχ, hcχs⟩ := SatImpliesLines.conjuncts_consts hφ
  refine
    { finite := hℓ.finite.image ρ
      a_mem := Set.mem_image_of_mem ρ hℓ.a_mem
      B_sub := fun δ η => Set.image_mono (hℓ.B_sub δ η)
      wst_sub := ?_
      wst_card := ?_
      L1_le₁ := SatImpliesLines.rename_linOrd hρ _ hℓ.L1_le₁
      L1_le₂ := SatImpliesLines.rename_linOrd hρ _ hℓ.L1_le₂
      L1_one := ?_
      L1_two := ?_
      L1_succ := ?_
      L2 := ?_
      L3 := ?_ }
  · rintro _ ⟨b, hb, rfl⟩
    rw [SatImpliesLines.rename_wst hρ hb]
    rintro _ ⟨w, hw, rfl⟩
    have hwb := hℓ.wst_sub b hb hw
    exact ⟨⟨w, hwb.1, rfl⟩, fun h => hwb.2 (hρ hwb.1 hb h)⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [SatImpliesLines.rename_wst hρ hb,
      (hρ.mono fun w hw => (hℓ.wst_sub b hb hw).1).ncard_image]
    exact hℓ.wst_card b hb
  · rintro _ ⟨b, hb, rfl⟩
    rw [SatImpliesLines.asg_rename]
    exact (SatImpliesLines.rename_sat hρ (asg b b) (fun v => by cases v <;> exact hb) χ hφ.1
      hcχ).2 (hℓ.L1_one b hb)
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc', rfl⟩ hne
    rw [SatImpliesLines.asg_rename]
    exact (SatImpliesLines.rename_sat hρ (asg b c)
      (fun v => by cases v; exacts [hb, hc']) χ hφ.1 hcχ).2
      (hℓ.L1_two b hb c hc' fun h => hne (by rw [h]))
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc', rfl⟩ hs
    obtain ⟨h₁, h₂⟩ := hℓ.L1_succ b hb c hc' ((SatImpliesLines.rename_ord hρ _ hb hc').1 hs)
    refine ⟨(SatImpliesLines.rename_strict hρ _ hb hc').2 h₁, ?_⟩
    rintro ⟨_, ⟨d, hd, rfl⟩, h₃, h₄⟩
    exact h₂ ⟨d, hd, (SatImpliesLines.rename_strict hρ _ hb hd).1 h₃,
      (SatImpliesLines.rename_strict hρ _ hd hc').1 h₄⟩
  · intro α hα δ η
    have hside : (SatImpliesLines.rename ρ ℓ).side δ = ρ '' ℓ.side δ := by
      cases δ
      · exact SatImpliesLines.rename_below hρ hℓ.a_mem
      · exact SatImpliesLines.rename_above hρ hℓ.a_mem
    have hsub : ℓ.side δ ⊆ ℓ.dom := by
      cases δ <;> exact fun b hb => hb.1
    rw [hside]
    show (SatImpliesLines.rename ρ ℓ).ofType (scott χ χs) α (ρ '' ℓ.B δ η) = _
    rw [SatImpliesLines.rename_ofType _ hc hρ α (hℓ.B_sub δ η),
      SatImpliesLines.rename_ofType _ hc hρ α hsub,
      SatImpliesLines.rename_extreme hρ _ η (fun b hb => hsub hb.1), hℓ.L2 α hα δ η]
  · intro t
    obtain ⟨w, hw, hsat⟩ := hℓ.L3 t
    have hwd : w ∈ ℓ.dom := (hℓ.wst_sub ℓ.a hℓ.a_mem hw).1
    refine ⟨ρ w, ?_, ?_⟩
    · show ρ w ∈ (SatImpliesLines.rename ρ ℓ).wst (ρ ℓ.a)
      rw [SatImpliesLines.rename_wst hρ hℓ.a_mem]
      exact ⟨w, hw, rfl⟩
    · show (SatImpliesLines.rename ρ ℓ).str.Sat (asg (ρ ℓ.a) (ρ w)) (χs t)
      rw [SatImpliesLines.asg_rename]
      exact (SatImpliesLines.rename_sat hρ (asg ℓ.a w)
        (fun v => by cases v; exacts [hℓ.a_mem, hwd]) (χs t) (hφ.2.1 t) (hcχs t)).2 hsat

/-- The rules (G1)–(G4) for two consecutive processing lines survive a renaming of the two lines
that agrees on their common elements and is injective on the union of their domains. -/
theorem SatImpliesLines.rename_glue {ν κ A : Type} [Nonempty A] {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (hφ : IsNormalForm O χ χs) {ρ ρ' : A → ℕ} {ℓ ℓ' : Line ν κ A}
    (hρ : Set.InjOn ρ ℓ.dom) (hρ' : Set.InjOn ρ' ℓ'.dom)
    (hagree : ∀ b ∈ ℓ.dom ∩ ℓ'.dom, ρ' b = ρ b)
    (hjoint : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ'.dom, ρ b = ρ' c → b = c)
    (hℓ : IsProcessingLine χ χs ℓ) (hℓ' : IsProcessingLine χ χs ℓ') (hG : Glue χ χs ℓ ℓ') :
    Glue χ χs (SatImpliesLines.rename ρ ℓ) (SatImpliesLines.rename ρ' ℓ') := by
  have hc : (scott χ χs).consts = ∅ := (SatImpliesLines.conjuncts_consts hφ).1
  obtain ⟨ha, ha'⟩ := hG.G1_mem
  have hea : ρ' ℓ.a = ρ ℓ.a := hagree _ ha
  have hea' : ρ' ℓ'.a = ρ ℓ'.a := hagree _ ha'
  -- a common name of the two renamed lines names one common element of the two lines
  have hcommon : ∀ n ∈ (SatImpliesLines.rename ρ ℓ).dom ∩ (SatImpliesLines.rename ρ' ℓ').dom,
      ∃ b ∈ ℓ.dom ∩ ℓ'.dom, ρ b = n ∧ ρ' b = n := by
    rintro n ⟨⟨b, hb, rfl⟩, ⟨c, hc', hcb⟩⟩
    have hbc : b = c := hjoint b hb c hc' hcb.symm
    subst hbc
    exact ⟨b, ⟨hb, hc'⟩, rfl, hcb⟩
  -- the crossing element, renamed
  have hcsub : ∀ α, crossing (scott χ χs) ℓ ℓ' α ⊆ ℓ.dom ∩ ℓ'.dom := by
    rintro α b ⟨rfl, _⟩
    exact ha'
  have hcross : ∀ α, crossing (scott χ χs) (SatImpliesLines.rename ρ ℓ)
      (SatImpliesLines.rename ρ' ℓ') α = ρ '' crossing (scott χ χs) ℓ ℓ' α := by
    intro α
    have htp : tp1 O (scott χ χs) (SatImpliesLines.rename ρ ℓ).str (ρ' ℓ'.a) =
        tp1 O (scott χ χs) ℓ.str ℓ'.a := by
      rw [hea', SatImpliesLines.rename_tp1 _ hc hρ ha'.1]
    ext n
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨ℓ'.a, ⟨rfl, htp.symm.trans h⟩, hea'.symm⟩
    · rintro ⟨b, ⟨rfl, h⟩, rfl⟩
      exact ⟨hea'.symm, htp.trans h⟩
  refine
    { G1_mem := ⟨⟨⟨ℓ.a, ha.1, rfl⟩, ⟨ℓ.a, ha.2, hea⟩⟩,
        ⟨⟨ℓ'.a, ha'.1, hea'.symm⟩, ⟨ℓ'.a, ha'.2, rfl⟩⟩⟩
      G1_succ := ?_
      G2_same := ?_
      G2_wst := ?_
      G3_above := ?_
      G3_below := ?_
      G4_below := ?_
      G4_above := ?_ }
  · constructor
    · show (SatImpliesLines.rename ρ ℓ).str.ord (.succ 2) (ρ ℓ.a) (ρ' ℓ'.a)
      rw [hea']
      exact (SatImpliesLines.rename_ord hρ _ ha.1 ha'.1).2 hG.G1_succ.1
    · show (SatImpliesLines.rename ρ' ℓ').str.ord (.succ 2) (ρ ℓ.a) (ρ' ℓ'.a)
      rw [← hea]
      exact (SatImpliesLines.rename_ord hρ' _ ha.2 ha'.2).2 hG.G1_succ.2
  · constructor
    · intro p hp ts hlen hts
      have hinv : ∀ t ∈ ts, ∃ b ∈ ℓ.dom ∩ ℓ'.dom, Function.invFunOn ρ ℓ.dom t = b ∧
          Function.invFunOn ρ' ℓ'.dom t = b := by
        intro t ht
        obtain ⟨b, hb, h₁, h₂⟩ := hcommon t (hts t ht)
        refine ⟨b, hb, ?_, ?_⟩
        · rw [← h₁]
          exact SatImpliesLines.inv_apply hρ hb.1
        · rw [← h₂]
          exact SatImpliesLines.inv_apply hρ' hb.2
      have hmap : ts.map (Function.invFunOn ρ ℓ.dom) = ts.map (Function.invFunOn ρ' ℓ'.dom) :=
        List.map_congr_left fun t ht => by
          obtain ⟨b, _, e₁, e₂⟩ := hinv t ht
          rw [e₁, e₂]
      show ℓ.str.rel p.1 (ts.map (Function.invFunOn ρ ℓ.dom)) ↔
        ℓ'.str.rel p.1 (ts.map (Function.invFunOn ρ' ℓ'.dom))
      rw [← hmap]
      refine hG.G2_same.1 p hp _ (by rw [List.length_map]; exact hlen) ?_
      intro a hmem
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hmem
      obtain ⟨b, hb, e₁, _⟩ := hinv t ht
      rw [e₁]
      exact hb
    · intro o ho n hn n' hn'
      obtain ⟨b, hb, rfl, h₂⟩ := hcommon n hn
      obtain ⟨c, hc', rfl, h₂'⟩ := hcommon n' hn'
      refine ((SatImpliesLines.rename_ord hρ o hb.1 hc'.1).trans
        (hG.G2_same.2 o ho b hb c hc')).trans ?_
      rw [← h₂, ← h₂']
      exact (SatImpliesLines.rename_ord hρ' o hb.2 hc'.2).symm
  · intro n hn
    obtain ⟨b, hb, rfl, h₂⟩ := hcommon n hn
    have hw := hG.G2_wst b hb
    have e₂ : (SatImpliesLines.rename ρ' ℓ').wst (ρ b) = ρ' '' ℓ'.wst b := by
      rw [← h₂]
      exact SatImpliesLines.rename_wst hρ' hb.2
    rw [SatImpliesLines.rename_wst hρ hb.1, e₂]
    ext x
    constructor
    · rintro ⟨⟨w, hw₁, rfl⟩, ⟨c, hc', hcw⟩⟩
      have hwd : w ∈ ℓ.dom := (hℓ.wst_sub b hb.1 hw₁).1
      have hwc : w = c := hjoint w hwd c hc' hcw.symm
      subst hwc
      have hmem : w ∈ ℓ'.wst b ∩ ℓ.dom := by
        rw [← hw]
        exact ⟨hw₁, hc'⟩
      exact ⟨⟨w, hmem.1, hagree w ⟨hwd, hc'⟩⟩, ⟨w, hwd, rfl⟩⟩
    · rintro ⟨⟨w, hw₁, rfl⟩, ⟨c, hc', hcw⟩⟩
      have hwd : w ∈ ℓ'.dom := (hℓ'.wst_sub b hb.2 hw₁).1
      have hcw' : c = w := hjoint c hc' w hwd hcw
      subst hcw'
      have hmem : c ∈ ℓ.wst b ∩ ℓ'.dom := by
        rw [hw]
        exact ⟨hw₁, hc'⟩
      exact ⟨⟨c, hmem.1, (hagree c ⟨hc', hwd⟩).symm⟩, ⟨c, hwd, rfl⟩⟩
  · rw [SatImpliesLines.rename_above hρ hℓ.a_mem, SatImpliesLines.rename_above hρ' hℓ'.a_mem]
    rintro _ ⟨⟨b, hb, rfl⟩, hne⟩
    have hne' : b ≠ ℓ'.a := fun h => hne (by rw [h]; exact hea'.symm)
    have hb' : b ∈ ℓ'.above := hG.G3_above ⟨hb, hne'⟩
    exact ⟨b, hb', hagree b ⟨hb.1, hb'.1⟩⟩
  · rw [SatImpliesLines.rename_below hρ' hℓ'.a_mem, SatImpliesLines.rename_below hρ hℓ.a_mem]
    rintro _ ⟨⟨b, hb, rfl⟩, hne⟩
    have hne' : b ≠ ℓ'.a := fun h => hne (by rw [h]; rfl)
    have hb' : b ∈ ℓ.below := hG.G3_below ⟨hb, hne'⟩
    exact ⟨b, hb', (hagree b ⟨hb'.1, hb.1⟩).symm⟩
  · intro α hα η
    have hX : ℓ.ofType (scott χ χs) α (ℓ.B .below η) ∪ crossing (scott χ χs) ℓ ℓ' α ⊆ ℓ.dom :=
      Set.union_subset (fun b hb => hℓ.B_sub _ _ hb.1) fun b hb => (hcsub α hb).1
    have hS : ℓ'.ofType (scott χ χs) α (ℓ'.B .below η) ⊆ ℓ.dom ∩ ℓ'.dom := by
      intro b hb
      refine ⟨?_, hℓ'.B_sub _ _ hb.1⟩
      rw [hG.G4_below α hα η] at hb
      exact hX (LineFacts.extremal_subset _ _ _ _ hb)
    show (SatImpliesLines.rename ρ' ℓ').ofType (scott χ χs) α (ρ' '' ℓ'.B .below η) =
      (SatImpliesLines.rename ρ ℓ).extreme (m + 1) η
        ((SatImpliesLines.rename ρ ℓ).ofType (scott χ χs) α (ρ '' ℓ.B .below η) ∪
          crossing (scott χ χs) (SatImpliesLines.rename ρ ℓ) (SatImpliesLines.rename ρ' ℓ') α)
    rw [SatImpliesLines.rename_ofType _ hc hρ' α (hℓ'.B_sub _ _),
      SatImpliesLines.rename_ofType _ hc hρ α (hℓ.B_sub _ _), hcross α, ← Set.image_union,
      SatImpliesLines.rename_extreme hρ _ η hX, ← hG.G4_below α hα η]
    exact Set.image_congr fun b hb => hagree b (hS hb)
  · intro α hα η
    have hcross' : crossing (scott χ χs) (SatImpliesLines.rename ρ ℓ)
        (SatImpliesLines.rename ρ' ℓ') α = ρ' '' crossing (scott χ χs) ℓ ℓ' α := by
      rw [hcross α]
      exact (Set.image_congr fun b hb => hagree b (hcsub α hb)).symm
    have hX : ℓ'.ofType (scott χ χs) α (ℓ'.B .above η) ∪ crossing (scott χ χs) ℓ ℓ' α ⊆
        ℓ'.dom :=
      Set.union_subset (fun b hb => hℓ'.B_sub _ _ hb.1) fun b hb => (hcsub α hb).2
    have hS : ℓ.ofType (scott χ χs) α (ℓ.B .above η) ⊆ ℓ.dom ∩ ℓ'.dom := by
      intro b hb
      refine ⟨hℓ.B_sub _ _ hb.1, ?_⟩
      rw [hG.G4_above α hα η] at hb
      exact hX (LineFacts.extremal_subset _ _ _ _ hb)
    show (SatImpliesLines.rename ρ ℓ).ofType (scott χ χs) α (ρ '' ℓ.B .above η) =
      (SatImpliesLines.rename ρ' ℓ').extreme (m + 1) η
        ((SatImpliesLines.rename ρ' ℓ').ofType (scott χ χs) α (ρ' '' ℓ'.B .above η) ∪
          crossing (scott χ χs) (SatImpliesLines.rename ρ ℓ) (SatImpliesLines.rename ρ' ℓ') α)
    rw [SatImpliesLines.rename_ofType _ hc hρ α (hℓ.B_sub _ _),
      SatImpliesLines.rename_ofType _ hc hρ' α (hℓ'.B_sub _ _), hcross', ← Set.image_union,
      SatImpliesLines.rename_extreme hρ' _ η hX, ← hG.G4_above α hα η]
    exact (Set.image_congr fun b hb => hagree b (hS hb)).symm

/-- The `i`-th line of the renamed sequence is the `i`-th line, renamed by `ρ i`. -/
theorem SatImpliesLines.rename_getElem? {ν κ A : Type} [Nonempty A] (ls : List (Line ν κ A))
    (ρ : ℕ → A → ℕ) (i : ℕ) (ℓ₁ : Line ν κ ℕ)
    (h : (ls.mapIdx fun i ℓ => SatImpliesLines.rename (ρ i) ℓ)[i]? = some ℓ₁) :
    ∃ ℓ, ls[i]? = some ℓ ∧ ℓ₁ = SatImpliesLines.rename (ρ i) ℓ := by
  rw [List.getElem?_mapIdx] at h
  cases hl : ls[i]? with
  | none =>
    rw [hl] at h
    cases h
  | some ℓ =>
    rw [hl] at h
    exact ⟨ℓ, rfl, (Option.some.inj h).symm⟩

/-- A set of at most `L` elements can be named injectively by numbers of `{1, …, 2L}` outside a
finite set of at most `L` numbers that are taken. -/
theorem SatImpliesLines.fresh_names {A : Type} [Finite A] (L : ℕ) (T : Set ℕ) (hT : T.Finite)
    (hTL : T.ncard ≤ L) (S : Set A) (hS : S.ncard ≤ L) :
    ∃ f : A → ℕ, Set.InjOn f S ∧ ∀ b ∈ S, (1 ≤ f b ∧ f b ≤ 2 * L) ∧ f b ∉ T := by
  have hI : (Set.Icc 1 (2 * L)).ncard = 2 * L := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hle : (Set.Icc 1 (2 * L)).ncard ≤ (Set.Icc 1 (2 * L) \ T).ncard + T.ncard :=
    Set.ncard_le_ncard_sdiff_add_ncard _ _ hT
  have hcard : S.ncard ≤ (Set.Icc 1 (2 * L) \ T).ncard := by
    omega
  have hUfin : (Set.Icc 1 (2 * L) \ T).Finite := (Set.finite_Icc 1 (2 * L)).subset Set.sdiff_subset
  have hencard : S.encard ≤ (Set.Icc 1 (2 * L) \ T).encard := by
    rw [← (Set.toFinite S).cast_ncard_eq, ← hUfin.cast_ncard_eq]
    exact_mod_cast hcard
  obtain ⟨f, hf, hinj⟩ := (Set.toFinite S).exists_injOn_of_encard_le hencard
  exact ⟨f, hinj, fun b hb => ⟨(hf hb).1, (hf hb).2⟩⟩

/-- A finite model of the sentence all of whose lines have at most `L` elements.

Paper: "Take $\strA^{*}$ from Lemma~\ref{lem:small-lines},"
Paper uses: Lax238815.SmallLines.small_lines -/
theorem SatImpliesLines.step1 {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (hφ : IsNormalForm O χ χs) (hsat : FinSat O (scott χ χs)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Model χ χs A),
      ∀ a, (𝔄.lineOf a).dom.ncard ≤ boundL χ χs := by
  obtain ⟨A, hA, hA', 𝔄, hord, hmod⟩ := hsat
  obtain ⟨𝔄', _, _, _, hsmall⟩ := Lax238815.SmallLines.small_lines χ χs hφ A 𝔄 hord hmod
  exact ⟨A, hA, hA', 𝔄', hsmall⟩

/-- The elements of a finite model, listed upwards in the order `⪯₂`.

Paper: "let $\ela_1 \less_2 \cdots \less_2 \ela_k$ be its elements,"
Paper uses: none -/
theorem SatImpliesLines.step2 {ν κ : Type} {m : ℕ} {χ : Formula ν κ}
    {χs : Fin m → Formula ν κ} (A : Type) [Finite A] (𝔄 : Model χ χs A) :
    ∃ as : List A, as.Pairwise (strict (𝔄.str.ord (.le 2))) ∧ ∀ a : A, a ∈ as := by
  classical
  have hlin : IsLinOrd (𝔄.str.ord (.le 2)) := 𝔄.ordered.1 2 (Or.inr (Or.inl rfl))
  let _ : Fintype A := Fintype.ofFinite A
  have : Std.Total (𝔄.str.ord (.le 2)) := ⟨hlin.total⟩
  have : IsTrans A (𝔄.str.ord (.le 2)) := ⟨hlin.trans⟩
  have hperm := List.perm_insertionSort (𝔄.str.ord (.le 2)) (Finset.univ : Finset A).toList
  have hsorted := List.pairwise_insertionSort (𝔄.str.ord (.le 2)) (Finset.univ : Finset A).toList
  have hnodup : ((Finset.univ : Finset A).toList.insertionSort (𝔄.str.ord (.le 2))).Nodup :=
    hperm.nodup_iff.2 (Finset.nodup_toList _)
  refine ⟨_, ?_, fun a => hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ a))⟩
  exact (hsorted.and hnodup).imp fun h => ⟨h.1, fun h' => h.2 (hlin.antisymm _ _ h.1 h')⟩

/-- The lines of the elements of a model are processing lines.

Paper: "By Lemmas~\ref{lem:model-line} and~\ref{lem:model-gluing}, these are processing
lines …"
Paper uses: Lax238815.ModelLine.model_line -/
theorem SatImpliesLines.step3 {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (as : List A) :
    ∀ ℓ ∈ as.map 𝔄.lineOf, IsProcessingLine χ χs ℓ := by
  intro ℓ hℓ
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hℓ
  exact Lax238815.ModelLine.model_line χ χs hφ A 𝔄 a

/-- The lines of the elements of a model, taken upwards, satisfy the gluing rules. In Lean,
`Satisfied` also contains that every member is a processing line; the proof of the lemma takes
that clause from Lemma 6.5 (`step3`), as the paper does.

Paper: "By Lemmas~\ref{lem:model-line} and~\ref{lem:model-gluing}, these are processing lines
that satisfy the gluing rules, …"
Paper uses: Lax238815.ModelGluing.model_gluing -/
theorem SatImpliesLines.step4 {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as) :
    Satisfied χ χs (as.map 𝔄.lineOf) := by
  exact Lax238815.ModelGluing.model_gluing χ χs hφ A 𝔄 as hsorted hall

/-- A renaming, line by line, of the elements of a sequence of lines with at most `L` elements
each: the `i`-th line is renamed by `ρ i`, injectively and by numbers of `{1, …, 2L}`; an element
of two consecutive lines keeps its name, and a new element of the later one gets a number unused
in the earlier one.

Paper: "Rename their elements line by line: those of~$\lambda_1$ arbitrarily, and each
element of $\domP_{i+1} \setminus \domP_i$ to a number unused in~$\lambda_i$
and~$\lambda_{i+1}$; one is free, as fewer than $2\rmL$ are taken."
Paper uses: none -/
theorem SatImpliesLines.step5 {ν κ A : Type} [Finite A] (ls : List (Line ν κ A)) (L : ℕ)
    (hL : ∀ ℓ ∈ ls, ℓ.dom.ncard ≤ L) :
    ∃ ρ : ℕ → A → ℕ,
      (∀ (i : ℕ) (ℓ : Line ν κ A), ls[i]? = some ℓ → Set.InjOn (ρ i) ℓ.dom) ∧
      (∀ (i : ℕ) (ℓ : Line ν κ A), ls[i]? = some ℓ →
        ∀ b ∈ ℓ.dom, 1 ≤ ρ i b ∧ ρ i b ≤ 2 * L) ∧
      ∀ (i : ℕ) (ℓ ℓ' : Line ν κ A), ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
        (∀ b ∈ ℓ.dom ∩ ℓ'.dom, ρ (i + 1) b = ρ i b) ∧
        ∀ b ∈ ℓ'.dom \ ℓ.dom, ρ (i + 1) b ∉ ρ i '' ℓ.dom := by
  classical
  -- `f` renames the `i`-th line injectively, by numbers of `{1, …, 2L}`
  let Good : ℕ → (A → ℕ) → Prop := fun i f => ∀ ℓ : Line ν κ A, ls[i]? = some ℓ →
    Set.InjOn f ℓ.dom ∧ ∀ b ∈ ℓ.dom, 1 ≤ f b ∧ f b ≤ 2 * L
  -- `g` continues `f` from the `i`-th line to the next one
  let Link : ℕ → (A → ℕ) → (A → ℕ) → Prop := fun i f g => ∀ ℓ ℓ' : Line ν κ A,
    ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
      (∀ b ∈ ℓ.dom ∩ ℓ'.dom, g b = f b) ∧ ∀ b ∈ ℓ'.dom \ ℓ.dom, g b ∉ f '' ℓ.dom
  -- the first line is renamed arbitrarily
  have hfirst : ∃ f, Good 0 f := by
    cases h : ls[0]? with
    | none =>
      refine ⟨fun _ => 0, fun ℓ hℓ => ?_⟩
      rw [h] at hℓ
      cases hℓ
    | some ℓ₀ =>
      obtain ⟨f, hf, hf'⟩ := SatImpliesLines.fresh_names L ∅ Set.finite_empty
        (by rw [Set.ncard_empty]; exact Nat.zero_le L) ℓ₀.dom (hL ℓ₀ (List.mem_of_getElem? h))
      refine ⟨f, fun ℓ hℓ => ?_⟩
      rw [h] at hℓ
      cases hℓ
      exact ⟨hf, fun b hb => (hf' b hb).1⟩
  -- the new elements of the next line get numbers unused in the two lines
  have hstep : ∀ i f, Good i f → ∃ g, Good (i + 1) g ∧ Link i f g := by
    intro i f hf
    cases h' : ls[i + 1]? with
    | none =>
      refine ⟨f, fun ℓ hℓ => ?_, fun ℓ ℓ' _ hℓ' => ?_⟩
      · rw [h'] at hℓ
        cases hℓ
      · rw [h'] at hℓ'
        cases hℓ'
    | some ℓ' =>
      have hi : i < ls.length := by
        have := (List.getElem?_eq_some_iff.1 h').1
        omega
      have h : ls[i]? = some ls[i] := List.getElem?_eq_getElem hi
      obtain ⟨hfinj, hfnames⟩ := hf ls[i] h
      obtain ⟨e, he, he'⟩ := SatImpliesLines.fresh_names L (f '' ls[i].dom)
        ((Set.toFinite ls[i].dom).image f)
        (le_trans (Set.ncard_image_le (Set.toFinite _)) (hL _ (List.mem_of_getElem? h)))
        (ℓ'.dom \ ls[i].dom)
        (le_trans (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
          (hL _ (List.mem_of_getElem? h')))
      refine ⟨fun b => if b ∈ ls[i].dom then f b else e b, ?_, ?_⟩
      · intro ℓ'' hℓ''
        rw [h'] at hℓ''
        cases hℓ''
        refine ⟨?_, ?_⟩
        · intro b hb c hc hbc
          by_cases hb₁ : b ∈ ls[i].dom <;> by_cases hc₁ : c ∈ ls[i].dom
          · simp only [if_pos hb₁, if_pos hc₁] at hbc
            exact hfinj hb₁ hc₁ hbc
          · simp only [if_pos hb₁, if_neg hc₁] at hbc
            exact absurd ⟨b, hb₁, hbc⟩ (he' c ⟨hc, hc₁⟩).2
          · simp only [if_neg hb₁, if_pos hc₁] at hbc
            exact absurd ⟨c, hc₁, hbc.symm⟩ (he' b ⟨hb, hb₁⟩).2
          · simp only [if_neg hb₁, if_neg hc₁] at hbc
            exact he ⟨hb, hb₁⟩ ⟨hc, hc₁⟩ hbc
        · intro b hb
          by_cases hb₁ : b ∈ ls[i].dom
          · simp only [if_pos hb₁]
            exact hfnames b hb₁
          · simp only [if_neg hb₁]
            exact (he' b ⟨hb, hb₁⟩).1
      · intro ℓ₁ ℓ₂ h₁ h₂
        rw [h] at h₁
        rw [h'] at h₂
        cases h₁
        cases h₂
        refine ⟨fun b hb => if_pos hb.1, fun b hb => ?_⟩
        simp only [if_neg hb.2]
        exact (he' b hb).2
  choose! next hnext using hstep
  obtain ⟨f₀, hf₀⟩ := hfirst
  have hgood : ∀ i, Good i (Nat.rec f₀ (fun i f => next i f) i) := by
    intro i
    induction i with
    | zero => exact hf₀
    | succ i ih => exact (hnext i _ ih).1
  exact ⟨fun i => Nat.rec f₀ (fun i f => next i f) i, fun i ℓ h => (hgood i ℓ h).1,
    fun i ℓ h => (hgood i ℓ h).2, fun i ℓ ℓ' h h' => (hnext i _ (hgood i)).2 ℓ ℓ' h h'⟩

/-- On two consecutive lines, the renaming is one map `σ`, injective on the union of their
domains.

Paper: "The renaming is injective on every $\domP_i \cup \domP_{i+1}$,"
Paper uses: none -/
theorem SatImpliesLines.step6 {ν κ A : Type} (ls : List (Line ν κ A)) (ρ : ℕ → A → ℕ)
    (hinj : ∀ (i : ℕ) (ℓ : Line ν κ A), ls[i]? = some ℓ → Set.InjOn (ρ i) ℓ.dom)
    (hnext : ∀ (i : ℕ) (ℓ ℓ' : Line ν κ A), ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
      (∀ b ∈ ℓ.dom ∩ ℓ'.dom, ρ (i + 1) b = ρ i b) ∧
      ∀ b ∈ ℓ'.dom \ ℓ.dom, ρ (i + 1) b ∉ ρ i '' ℓ.dom) :
    ∀ (i : ℕ) (ℓ ℓ' : Line ν κ A), ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
      ∃ σ : A → ℕ, Set.InjOn σ (ℓ.dom ∪ ℓ'.dom) ∧
        Set.EqOn σ (ρ i) ℓ.dom ∧ Set.EqOn σ (ρ (i + 1)) ℓ'.dom := by
  intro i ℓ ℓ' hℓ hℓ'
  obtain ⟨hagree, hfresh⟩ := hnext i ℓ ℓ' hℓ hℓ'
  classical
  refine ⟨fun b => if b ∈ ℓ.dom then ρ i b else ρ (i + 1) b, ?_, fun b hb => if_pos hb, ?_⟩
  · intro b hb c hc hbc
    by_cases hb₁ : b ∈ ℓ.dom <;> by_cases hc₁ : c ∈ ℓ.dom
    · simp only [if_pos hb₁, if_pos hc₁] at hbc
      exact hinj i ℓ hℓ hb₁ hc₁ hbc
    · simp only [if_pos hb₁, if_neg hc₁] at hbc
      exact absurd ⟨b, hb₁, hbc⟩ (hfresh c ⟨hc.resolve_left hc₁, hc₁⟩)
    · simp only [if_neg hb₁, if_pos hc₁] at hbc
      exact absurd ⟨c, hc₁, hbc.symm⟩ (hfresh b ⟨hb.resolve_left hb₁, hb₁⟩)
    · simp only [if_neg hb₁, if_neg hc₁] at hbc
      exact hinj (i + 1) ℓ' hℓ' (hb.resolve_left hb₁) (hc.resolve_left hc₁) hbc
  · intro b hb
    by_cases hb₁ : b ∈ ℓ.dom
    · show (if b ∈ ℓ.dom then ρ i b else ρ (i + 1) b) = ρ (i + 1) b
      rw [if_pos hb₁]
      exact (hagree b ⟨hb₁, hb⟩).symm
    · exact if_neg hb₁

/-- A sequence of processing lines that satisfies the gluing rules still does so after its lines
are renamed by maps that are injective on every line and on every two consecutive lines; in
particular every renamed line is again a processing line.

Paper: "so it preserves the~rules."
Paper uses: none -/
theorem SatImpliesLines.step7 {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (hφ : IsNormalForm O χ χs) {A : Type} [Nonempty A]
    (ls : List (Line ν κ A)) (ρ : ℕ → A → ℕ)
    (hlines : ∀ ℓ ∈ ls, IsProcessingLine χ χs ℓ) (hglue : Satisfied χ χs ls)
    (hinj : ∀ (i : ℕ) (ℓ : Line ν κ A), ls[i]? = some ℓ → Set.InjOn (ρ i) ℓ.dom)
    (hunion : ∀ (i : ℕ) (ℓ ℓ' : Line ν κ A), ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
      ∃ σ : A → ℕ, Set.InjOn σ (ℓ.dom ∪ ℓ'.dom) ∧
        Set.EqOn σ (ρ i) ℓ.dom ∧ Set.EqOn σ (ρ (i + 1)) ℓ'.dom) :
    Satisfied χ χs (ls.mapIdx fun i ℓ => SatImpliesLines.rename (ρ i) ℓ) := by
  refine
    { nonempty := fun h => hglue.nonempty (List.mapIdx_eq_nil_iff.1 h)
      lines := ?_
      initial := ?_
      final := ?_
      glue := ?_ }
  · intro ℓ₁ h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨ℓ, hℓ, rfl⟩ := SatImpliesLines.rename_getElem? ls ρ i ℓ₁ hi
    exact SatImpliesLines.rename_processingLine hφ (hinj i ℓ hℓ)
      (hlines ℓ (List.mem_of_getElem? hℓ))
  · intro ℓ₁ h
    rw [List.head?_eq_getElem?] at h
    obtain ⟨ℓ, hℓ, rfl⟩ := SatImpliesLines.rename_getElem? ls ρ 0 ℓ₁ h
    have hinit : ℓ.below = {ℓ.a} := hglue.initial ℓ (by rw [List.head?_eq_getElem?]; exact hℓ)
    show (SatImpliesLines.rename (ρ 0) ℓ).below = {ρ 0 ℓ.a}
    rw [SatImpliesLines.rename_below (hinj 0 ℓ hℓ) (hlines ℓ (List.mem_of_getElem? hℓ)).a_mem,
      hinit, Set.image_singleton]
  · intro ℓ₁ h
    rw [List.getLast?_eq_getElem?, List.length_mapIdx] at h
    obtain ⟨ℓ, hℓ, rfl⟩ := SatImpliesLines.rename_getElem? ls ρ _ ℓ₁ h
    have hfin : ℓ.above = ∅ := hglue.final ℓ (by rw [List.getLast?_eq_getElem?]; exact hℓ)
    show (SatImpliesLines.rename (ρ (ls.length - 1)) ℓ).above = ∅
    rw [SatImpliesLines.rename_above (hinj _ ℓ hℓ) (hlines ℓ (List.mem_of_getElem? hℓ)).a_mem,
      hfin, Set.image_empty]
  · intro i ℓ₁ ℓ₂ h₁ h₂
    obtain ⟨ℓ, hℓ, rfl⟩ := SatImpliesLines.rename_getElem? ls ρ i ℓ₁ h₁
    obtain ⟨ℓ', hℓ', rfl⟩ := SatImpliesLines.rename_getElem? ls ρ (i + 1) ℓ₂ h₂
    obtain ⟨σ, hσ, e₁, e₂⟩ := hunion i ℓ ℓ' hℓ hℓ'
    refine SatImpliesLines.rename_glue hφ (hinj i ℓ hℓ) (hinj (i + 1) ℓ' hℓ') ?_ ?_
      (hlines ℓ (List.mem_of_getElem? hℓ)) (hlines ℓ' (List.mem_of_getElem? hℓ'))
      (hglue.glue i ℓ ℓ' hℓ hℓ')
    · intro b hb
      rw [← e₁ hb.1, ← e₂ hb.2]
    · intro b hb c hc h
      refine hσ (Or.inl hb) (Or.inr hc) ?_
      rw [e₁ hb, e₂ hc]
      exact h

/-- Not in the paper: an injective renaming keeps the number of elements of a line, and the
elements of a renamed line are the numbers chosen as names.
Paper uses: none -/
theorem SatImpliesLines.renamed_small {ν κ A : Type} [Nonempty A] (ls : List (Line ν κ A))
    (ρ : ℕ → A → ℕ) (L : ℕ) (hL : ∀ ℓ ∈ ls, ℓ.dom.ncard ≤ L)
    (hinj : ∀ (i : ℕ) (ℓ : Line ν κ A), ls[i]? = some ℓ → Set.InjOn (ρ i) ℓ.dom)
    (hnames : ∀ (i : ℕ) (ℓ : Line ν κ A), ls[i]? = some ℓ →
      ∀ b ∈ ℓ.dom, 1 ≤ ρ i b ∧ ρ i b ≤ 2 * L) :
    ∀ ℓ ∈ ls.mapIdx (fun i ℓ => SatImpliesLines.rename (ρ i) ℓ),
      ℓ.dom.ncard ≤ L ∧ ∀ n ∈ ℓ.dom, 1 ≤ n ∧ n ≤ 2 * L := by
  intro ℓ₁ h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨ℓ, hℓ, rfl⟩ := SatImpliesLines.rename_getElem? ls ρ i ℓ₁ hi
  refine ⟨?_, ?_⟩
  · show (ρ i '' ℓ.dom).ncard ≤ L
    rw [(hinj i ℓ hℓ).ncard_image]
    exact hL ℓ (List.mem_of_getElem? hℓ)
  · rintro _ ⟨b, hb, rfl⟩
    exact hnames i ℓ hℓ b hb

/--
---
conclusion: Lax238815.SatImpliesLines.sat_implies_lines
assumptions:
  - Lax238815.SmallLines.small_lines
  - Lax238815.ModelLine.model_line
  - Lax238815.ModelGluing.model_gluing
---
A model with small lines is taken, and the lines of its elements, listed upwards, are processing
lines that satisfy the gluing rules. Their elements are renamed line by line by numbers of
`{1, …, 2L}`; the renaming is injective on every two consecutive lines, so the rules survive.
-/
theorem SatImpliesLines {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) :
    FinSat O (scott χ χs) →
    ∃ ls : List (Line ν κ ℕ), Satisfied χ χs ls ∧
      ∀ ℓ ∈ ls, ℓ.dom.ncard ≤ boundL χ χs ∧
        ∀ n ∈ ℓ.dom, 1 ≤ n ∧ n ≤ 2 * boundL χ χs := by
  intro hsat
  -- paper: "Take 𝔄* from Lemma 6.3,"
  obtain ⟨A, hA, hA', 𝔄, hsmall⟩ := Lax238815Proofs.SatImpliesLines.step1 χ χs hφ hsat
  -- paper: "let a₁ ≺₂ ⋯ ≺₂ a_k be its elements,"
  obtain ⟨as, hsorted, hall⟩ := Lax238815Proofs.SatImpliesLines.step2 A 𝔄
  -- paper: "and let λᵢ := pl^{𝔄*}(aᵢ)."
  obtain ⟨ls, hls⟩ : ∃ ls : List (Line ν κ A), ls = as.map 𝔄.lineOf := ⟨_, rfl⟩
  -- paper: "By Lemmas 6.5 and 6.6, these are processing lines that satisfy the gluing rules,"
  have hlines : ∀ ℓ ∈ ls, IsProcessingLine χ χs ℓ :=
    hls ▸ Lax238815Proofs.SatImpliesLines.step3 χ χs hφ A 𝔄 as
  have hglue : Satisfied χ χs ls :=
    hls ▸ Lax238815Proofs.SatImpliesLines.step4 χ χs hφ A 𝔄 as hsorted hall
  -- paper: "with at most L elements each."
  -- (the bound comes from the choice of 𝔄* in step1)
  have hL : ∀ ℓ ∈ ls, ℓ.dom.ncard ≤ boundL χ χs := by
    intro ℓ hℓ
    rw [hls] at hℓ
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hℓ
    exact hsmall a
  -- paper: "Rename their elements line by line: those of λ₁ arbitrarily, and each element of
  -- P_{i+1} ∖ P_i to a number unused in λᵢ and λ_{i+1}; one is free, as fewer than 2L are
  -- taken."
  obtain ⟨ρ, hinj, hnames, hnext⟩ :=
    Lax238815Proofs.SatImpliesLines.step5 ls (boundL χ χs) hL
  -- paper: "The renaming is injective on every P_i ∪ P_{i+1},"
  have hunion : ∀ (i : ℕ) (ℓ ℓ' : Line ν κ A), ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
      ∃ σ : A → ℕ, Set.InjOn σ (ℓ.dom ∪ ℓ'.dom) ∧
        Set.EqOn σ (ρ i) ℓ.dom ∧ Set.EqOn σ (ρ (i + 1)) ℓ'.dom :=
    Lax238815Proofs.SatImpliesLines.step6 ls ρ hinj hnext
  -- paper: "so it preserves the rules."
  have hrules : Satisfied χ χs
      (ls.mapIdx fun i ℓ => Lax238815Proofs.SatImpliesLines.rename (ρ i) ℓ) :=
    Lax238815Proofs.SatImpliesLines.step7 χ χs hφ ls ρ hlines hglue hinj hunion
  -- not in the paper: the renamed lines have as many elements as before, with the chosen names
  have hsmall' : ∀ ℓ ∈ ls.mapIdx (fun i ℓ => Lax238815Proofs.SatImpliesLines.rename (ρ i) ℓ),
      ℓ.dom.ncard ≤ boundL χ χs ∧ ∀ n ∈ ℓ.dom, 1 ≤ n ∧ n ≤ 2 * boundL χ χs :=
    Lax238815Proofs.SatImpliesLines.renamed_small ls ρ (boundL χ χs) hL hinj hnames
  exact ⟨_, hrules, hsmall'⟩

end Lax238815Proofs
