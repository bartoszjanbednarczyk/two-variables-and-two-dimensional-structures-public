import Lax238815.Surrogates
import Lax238815.ArityIntended
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The fresh predicates depend only on the tuple

Claim A.1, in Step 2 of the reduction to Scott normal form: in an ordered model `𝔅` of the
output, the truth of `P_{R(w)}[b̄]` depends only on the tuple `w[b̄]`. The paper turns every
tuple with at most two elements outside the constants into one fixed word `ŵ` and pair `ē`,
by replacing these elements by `x` and `y`. A substitution `ρ` with `ρ(w) = ŵ`, the
sentences `(♥)` and the remark on absent variables then show that `P_{R(ŵ)}[ē]` and
`P_{R(w)}[b̄]` have the same truth value, and `ŵ`, `ē` are the same for `w, b̄` and `w', b̄'`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ArityReduction

variable {ν κ : Type}

/-- The tuple `t` contains at most two elements outside `C`, the set of the elements denoted
by the constants of `φ`: all its other elements are among some `e₁`, `e₂`. -/
def Surrogates.AtMostTwoOutside {B : Type} (φ : Formula ν κ) (𝔅 : Struct (ν ⊕ Atom ν κ) κ B)
    (t : List B) : Prop :=
  ∃ e₁ e₂ : B, ∀ a ∈ t, (∃ c ∈ φ.consts, 𝔅.const c = a) ∨ a = e₁ ∨ a = e₂

/-- The word `ŵ` and the pair `ē = (e₁, e₂)` are a choice for the tuple `t`: `ŵ` is a word
over `C ∪ {x, y}`; it arises from `t` letter by letter, where an element denoted by a
constant of `φ` becomes this constant; and `ŵ[ē] = t`. -/
def Surrogates.Replaces {B : Type} (φ : Formula ν κ) (𝔅 : Struct (ν ⊕ Atom ν κ) κ B)
    (t : List B) (wHat : List (Term κ)) (e₁ e₂ : B) : Prop :=
  (∀ c, Term.const c ∈ wHat → c ∈ φ.consts) ∧
  (∃ f : B → Term κ, wHat = t.map f ∧ ∀ c ∈ φ.consts, f (𝔅.const c) = Term.const c) ∧
  tuple 𝔅 wHat e₁ e₂ = t

/-- The constants of a word `w` with `R(w) ∈ Γ⁺` are constants of `φ`. -/
theorem Surrogates.const_mem {φ : Formula ν κ} {R : ν} {w : List (Term κ)}
    (hw : Atom.rel R w ∈ GammaPlus φ) {c : κ} (hc : Term.const c ∈ w) : c ∈ φ.consts := by
  obtain ⟨γ, ⟨hγ, R', ts, rfl, -⟩, ρ, hρ, heq⟩ := hw
  simp only [substAtom, Atom.rel.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨s, hs, hsc⟩ := List.mem_map.1 hc
  cases s with
  | var v =>
    rcases hρ v with ⟨v', hv'⟩ | ⟨d, hd, hd'⟩
    · simp [substTerm, hv'] at hsc
    · simp only [substTerm, hd', Term.const.injEq] at hsc
      exact hsc ▸ hd
  | const d =>
    simp only [substTerm, Term.const.injEq] at hsc
    subst hsc
    exact ⟨_, hγ, Term.const d, hs, rfl⟩

/-- Paper: "The tuple w[b̄] contains at most two elements outside C."
Paper uses: none -/
theorem Surrogates.step1 {B : Type} (φ : Formula ν κ) (𝔅 : Struct (ν ⊕ Atom ν κ) κ B)
    (R : ν) (w : List (Term κ)) (hw : Atom.rel R w ∈ GammaPlus φ) (b₁ b₂ : B) :
    Surrogates.AtMostTwoOutside φ 𝔅 (tuple 𝔅 w b₁ b₂) := by
  refine ⟨b₁, b₂, fun a ha => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  cases s with
  | var v =>
    cases v
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | const c => exact Or.inl ⟨c, Surrogates.const_mem hw hs, rfl⟩

/-- Paper: "Replacing one of them by x and the other by y turns it into a word ŵ over
C ∪ {x, y} with ŵ[ē] = w[b̄] for some ē ∈ B²."
Paper uses: none -/
theorem Surrogates.step2 {B : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅) (t : List B)
    (ht : Surrogates.AtMostTwoOutside φ 𝔅 t) :
    ∃ (wHat : List (Term κ)) (e₁ e₂ : B), Surrogates.Replaces φ 𝔅 t wHat e₁ e₂ := by
  classical
  obtain ⟨e₁, e₂, he⟩ := ht
  let f : B → Term κ := fun a =>
    if h : ∃ c ∈ φ.consts, 𝔅.const c = a then Term.const h.choose
    else if a = e₁ then Term.var .x else Term.var .y
  have hfc : ∀ c ∈ φ.consts, f (𝔅.const c) = Term.const c := by
    intro c hc
    have h : ∃ c' ∈ φ.consts, 𝔅.const c' = 𝔅.const c := ⟨c, hc, rfl⟩
    simp only [f, dif_pos h]
    congr 1
    exact h𝔅.distinct _ h.choose_spec.1 _ hc h.choose_spec.2
  refine ⟨t.map f, e₁, e₂, ?_, ⟨f, rfl, hfc⟩, ?_⟩
  · intro c hc
    obtain ⟨a, -, ha⟩ := List.mem_map.1 hc
    by_cases h : ∃ c ∈ φ.consts, 𝔅.const c = a
    · simp only [f, dif_pos h, Term.const.injEq] at ha
      exact ha ▸ h.choose_spec.1
    · simp only [f, dif_neg h] at ha
      split_ifs at ha
  · unfold tuple
    rw [List.map_map]
    conv_rhs => rw [← List.map_id t]
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp, id]
    by_cases h : ∃ c ∈ φ.consts, 𝔅.const c = a
    · simp only [f, dif_pos h]
      exact h.choose_spec.2
    · simp only [f, dif_neg h]
      by_cases h₁ : a = e₁
      · simp only [if_pos h₁]
        exact h₁.symm
      · simp only [if_neg h₁]
        rcases he a ha with hC | h' | h'
        · exact absurd hC h
        · exact absurd h' h₁
        · exact h'.symm

/-- Paper: "Let ρ map every variable z of w to the letter that stands in ŵ at the positions
of z in w (it is well defined, since w[b̄] has the same element at all these positions), and
a variable that does not occur in w to itself."
Paper uses: none -/
theorem Surrogates.step4 {B : Type} (φ : Formula ν κ) (𝔅 : Struct (ν ⊕ Atom ν κ) κ B)
    (w : List (Term κ)) (b₁ b₂ : B) (wHat : List (Term κ)) (e₁ e₂ : B)
    (hwHat : Surrogates.Replaces φ 𝔅 (tuple 𝔅 w b₁ b₂) wHat e₁ e₂) :
    ∃ ρ : Var → Term κ, IsSubst φ ρ ∧
      (∀ (z : Var) (i : ℕ), w[i]? = some (Term.var z) → wHat[i]? = some (ρ z)) ∧
      (∀ z, Term.var z ∉ w → ρ z = Term.var z) := by
  classical
  obtain ⟨hword, ⟨f, rfl, -⟩, -⟩ := hwHat
  refine ⟨fun z => if Term.var z ∈ w then f (asg b₁ b₂ z) else Term.var z, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : Term.var z ∈ w
    · simp only [if_pos hz]
      have hmem : f (asg b₁ b₂ z) ∈ (tuple 𝔅 w b₁ b₂).map f :=
        List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hz, rfl⟩, rfl⟩
      cases hfz : f (asg b₁ b₂ z) with
      | var v' => exact Or.inl ⟨v', rfl⟩
      | const c => exact Or.inr ⟨c, hword c (hfz ▸ hmem), rfl⟩
    · simp only [if_neg hz]
      exact Or.inl ⟨z, rfl⟩
  · intro z i hi
    have hz : Term.var z ∈ w := List.mem_of_getElem? hi
    simp only [if_pos hz, tuple, List.getElem?_map, hi, Option.map_some]
    rfl
  · intro z hz
    simp only [if_neg hz]

/-- Paper: "Then ρ(w) = ŵ, and, for every variable z of w, ρ(z) denotes under ē the same
element as z under b̄."
Paper uses: none -/
theorem Surrogates.step5 {B : Type} (φ : Formula ν κ) (𝔅 : Struct (ν ⊕ Atom ν κ) κ B)
    (R : ν) (w : List (Term κ)) (hw : Atom.rel R w ∈ GammaPlus φ) (b₁ b₂ : B)
    (wHat : List (Term κ)) (e₁ e₂ : B)
    (hwHat : Surrogates.Replaces φ 𝔅 (tuple 𝔅 w b₁ b₂) wHat e₁ e₂) (ρ : Var → Term κ)
    (h4 : ∀ (z : Var) (i : ℕ), w[i]? = some (Term.var z) → wHat[i]? = some (ρ z)) :
    w.map (substTerm ρ) = wHat ∧
      ∀ z, Term.var z ∈ w → 𝔅.val (asg e₁ e₂) (ρ z) = asg b₁ b₂ z := by
  obtain ⟨-, ⟨f, hf, hfc⟩, htup⟩ := hwHat
  constructor
  · apply List.ext_getElem?
    intro i
    cases hi : w[i]? with
    | none => simp [hf, tuple, hi]
    | some s =>
      cases s with
      | var z =>
        rw [h4 z i hi]
        simp [hi, substTerm]
      | const c =>
        have hc := hfc c (Surrogates.const_mem hw (List.mem_of_getElem? hi))
        simp [hf, tuple, hi, substTerm, Struct.val, hc]
  · intro z hz
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
    have h1 := h4 z i hi
    have h2 := congrArg (fun l => l[i]?) htup
    simp only [tuple, List.getElem?_map, h1, hi, Option.map_some, Option.some.injEq] at h2
    exact h2

/-- Paper: "By (♥) and the remark above, 𝔅 ⊨ P_{R(ŵ)}[ē] if and only if 𝔅 ⊨ P_{R(w)}[b̄]."
Paper uses: Lax238815.ArityIntended.absent_variable -/
theorem Surrogates.step6 {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (R : ν) (w : List (Term κ)) (hw : Atom.rel R w ∈ GammaPlus φ) (b₁ b₂ : B)
    (wHat : List (Term κ)) (e₁ e₂ : B) (ρ : Var → Term κ) (hρ : IsSubst φ ρ)
    (h4' : ∀ z, Term.var z ∉ w → ρ z = Term.var z)
    (h5 : w.map (substTerm ρ) = wHat ∧
      ∀ z, Term.var z ∈ w → 𝔅.val (asg e₁ e₂) (ρ z) = asg b₁ b₂ z) :
    𝔅.Sat (asg e₁ e₂) (fresh (Atom.rel R wHat) Term.x Term.y) ↔
      𝔅.Sat (asg b₁ b₂) (fresh (Atom.rel R w) Term.x Term.y) := by
  obtain ⟨h5w, h5z⟩ := h5
  -- `(♥)` for `R(w)` and `ρ`, read at the pair `ē`
  have hheart : 𝔅.Sat (asg e₁ e₂) (fresh (Atom.rel R wHat) Term.x Term.y) ↔
      𝔅.rel (Sum.inr (Atom.rel R w))
        [𝔅.val (asg e₁ e₂) (ρ .x), 𝔅.val (asg e₁ e₂) (ρ .y)] := by
    have h := h𝔅.heart (Atom.rel R w) hw ρ hρ (asg e₁ e₂) e₁ e₂
    rw [FormulaFacts.update_update] at h
    simp only [Formula.iff, Formula.imp, Struct.Sat, substAtom, h5w] at h
    have h' : 𝔅.Sat (asg e₁ e₂) (fresh (Atom.rel R w) (ρ .x) (ρ .y)) ↔
        𝔅.rel (Sum.inr (Atom.rel R w))
          [𝔅.val (asg e₁ e₂) (ρ .x), 𝔅.val (asg e₁ e₂) (ρ .y)] := Iff.rfl
    rw [← h']
    tauto
  -- the remark: the truth of `P_{R(w)}` does not depend on an element of an absent variable
  obtain ⟨hx, hy⟩ := Lax238815.ArityIntended.absent_variable O φ hφ 𝔅 h𝔅 (Atom.rel R w) hw
  have hvars : ∀ z, Term.var z ∉ w → z ∉ (Atom.rel R w : Atom ν κ).vars := by
    rintro z hz ⟨s, hs, hzs⟩
    cases s with
    | var v =>
      have : z = v := hzs
      exact hz (this ▸ hs)
    | const c => exact hzs
  have hP : ∀ c d : B, 𝔅.Sat (asg c d) (fresh (Atom.rel R w) Term.x Term.y) ↔
      𝔅.rel (Sum.inr (Atom.rel R w)) [c, d] := fun c d => Iff.rfl
  have hfirst : ∀ d : B, 𝔅.rel (Sum.inr (Atom.rel R w)) [𝔅.val (asg e₁ e₂) (ρ .x), d] ↔
      𝔅.rel (Sum.inr (Atom.rel R w)) [b₁, d] := by
    intro d
    by_cases hxw : Term.var Var.x ∈ w
    · rw [h5z .x hxw]
      exact Iff.rfl
    · rw [h4' .x hxw, ← hP, ← hP]
      exact hx (hvars .x hxw) e₁ b₁ d
  have hsecond : 𝔅.rel (Sum.inr (Atom.rel R w)) [b₁, 𝔅.val (asg e₁ e₂) (ρ .y)] ↔
      𝔅.rel (Sum.inr (Atom.rel R w)) [b₁, b₂] := by
    by_cases hyw : Term.var Var.y ∈ w
    · rw [h5z .y hyw]
      exact Iff.rfl
    · rw [h4' .y hyw, ← hP, ← hP]
      exact hy (hvars .y hyw) b₁ e₂ b₂
  exact hheart.trans ((hfirst _).trans (hsecond.trans (hP b₁ b₂).symm))

/--
---
conclusion: Lax238815.Surrogates.surrogates
assumptions:
  - Lax238815.ArityIntended.absent_variable
---
Every tuple with at most two elements outside the constants gets one fixed word `ŵ` and pair
`ē`. For a word `w` and a pair `b̄`, a substitution `ρ` with `ρ(w) = ŵ`, the sentence `(♥)`
and the remark on absent variables give that `P_{R(ŵ)}[ē]` holds if and only if
`P_{R(w)}[b̄]` does; `w, b̄` and `w', b̄'` have the same tuple, hence the same `ŵ` and `ē`.
-/
theorem Surrogates {ν κ B : Type} [Finite B] [Nonempty B] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (R : ν) (w w' : List (Term κ))
    (hw : Atom.rel R w ∈ GammaPlus φ) (hw' : Atom.rel R w' ∈ GammaPlus φ)
    (b₁ b₂ b₁' b₂' : B) (heq : tuple 𝔅 w b₁ b₂ = tuple 𝔅 w' b₁' b₂') :
    𝔅.Sat (asg b₁ b₂) (fresh (Atom.rel R w) Term.x Term.y) ↔
      𝔅.Sat (asg b₁' b₂') (fresh (Atom.rel R w') Term.x Term.y) := by
  -- paper: "The tuple w[b̄] contains at most two elements outside C."
  have h1 : ∀ (v : List (Term κ)) (a₁ a₂ : B), Atom.rel R v ∈ GammaPlus φ →
      Lax238815Proofs.Surrogates.AtMostTwoOutside φ 𝔅 (tuple 𝔅 v a₁ a₂) :=
    fun v a₁ a₂ hv => Lax238815Proofs.Surrogates.step1 φ 𝔅 R v hv a₁ a₂
  -- paper: "Replacing one of them by x and the other by y turns it into a word ŵ over
  -- C ∪ {x, y} with ŵ[ē] = w[b̄] for some ē ∈ B²."
  have h2 : ∀ t : List B, Lax238815Proofs.Surrogates.AtMostTwoOutside φ 𝔅 t →
      ∃ (wHat : List (Term κ)) (e₁ e₂ : B), Lax238815Proofs.Surrogates.Replaces φ 𝔅 t wHat e₁ e₂ :=
    fun t ht => Lax238815Proofs.Surrogates.step2 O φ 𝔅 h𝔅 t ht
  -- paper: "We fix one such choice of ŵ and ē for every tuple."
  choose! wHat e₁ e₂ h3 using h2
  -- for every word `v` and pair `ā` in place of `w` and `b̄`; used for `w, b̄` and `w', b̄'`
  have h6 : ∀ (v : List (Term κ)) (a₁ a₂ : B), Atom.rel R v ∈ GammaPlus φ →
      (𝔅.Sat (asg (e₁ (tuple 𝔅 v a₁ a₂)) (e₂ (tuple 𝔅 v a₁ a₂)))
          (fresh (Atom.rel R (wHat (tuple 𝔅 v a₁ a₂))) Term.x Term.y) ↔
        𝔅.Sat (asg a₁ a₂) (fresh (Atom.rel R v) Term.x Term.y)) := by
    intro v a₁ a₂ hv
    -- the fixed choice for the tuple `v[ā]`
    have h3v := h3 (tuple 𝔅 v a₁ a₂) (h1 v a₁ a₂ hv)
    -- paper: "Let ρ map every variable z of w to the letter that stands in ŵ at the
    -- positions of z in w (it is well defined, since w[b̄] has the same element at all these
    -- positions), and a variable that does not occur in w to itself."
    obtain ⟨ρ, hρ, h4, h4'⟩ := Lax238815Proofs.Surrogates.step4 φ 𝔅 v a₁ a₂ _ _ _ h3v
    -- paper: "Then ρ(w) = ŵ, and, for every variable z of w, ρ(z) denotes under ē the same
    -- element as z under b̄."
    have h5 := Lax238815Proofs.Surrogates.step5 φ 𝔅 R v hv a₁ a₂ _ _ _ h3v ρ h4
    -- paper: "By (♥) and the remark above, 𝔅 ⊨ P_{R(ŵ)}[ē] if and only if
    -- 𝔅 ⊨ P_{R(w)}[b̄]."
    exact Lax238815Proofs.Surrogates.step6 O φ hφ 𝔅 h𝔅 R v hv a₁ a₂ _ _ _ ρ hρ h4' h5
  -- paper: "As ŵ and ē depend only on the tuple w[b̄], the same holds for w' and b̄'."
  have h7 := h6 w' b₁' b₂' hw'
  rw [← heq] at h7
  -- both sides are equivalent to P_{R(ŵ)}[ē] for the choice for w[b̄]
  exact (h6 w b₁ b₂ hw).symm.trans h7

end Lax238815Proofs
