import Mathlib.Logic.Equiv.Basic
import Lax238815.SwapDefinable
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The swapped order and successor are definable

In every ordered structure with `S(c, d)`, the formulas `θ_⪯` and `θ_S` define the swapped
order `⪯^{cd}` and its successor `S^{cd}`. The paper's justification is that swaps of
neighbours are local: `⪯^{ab}` differs from `⪯` on the pair `a, b` alone, and `S^{ab}` replaces
the pairs `(a⁻, a)`, `(a, b)`, `(b, b⁺)` of `S` by `(a⁻, b)`, `(b, a)`, `(a, b⁺)`. Once the
constants `c, d` name `a, b`, the two formulas say exactly this.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.SwapFormulas Lax238815.SwappedOrder

/-- Neighbours are distinct. -/
theorem SwapDefinable.ne_of_succOf {A : Type} {le : A → A → Prop} {a b : A} (hle : IsLinOrd le)
    (hab : succOf le a b) : a ≠ b := by
  rintro rfl
  exact hab.1.2 (hle.refl a)

/-- An element other than the neighbours `a, b` compares with `a` as it compares with `b`. -/
theorem SwapDefinable.le_iff_of_ne {A : Type} {le : A → A → Prop} {a b : A} (hle : IsLinOrd le)
    (hab : succOf le a b) {z : A} (hza : z ≠ a) (hzb : z ≠ b) :
    (le a z ↔ le b z) ∧ (le z a ↔ le z b) := by
  obtain ⟨⟨hab1, -⟩, hno⟩ := hab
  refine ⟨⟨fun h => ?_, fun h => hle.trans a b z hab1 h⟩,
    ⟨fun h => hle.trans z a b h hab1, fun h => ?_⟩⟩
  · by_contra hbz
    have hzb' : le z b := (hle.total z b).resolve_right hbz
    exact hno ⟨z, ⟨h, fun hza' => hza (hle.antisymm z a hza' h)⟩, ⟨hzb', hbz⟩⟩
  · by_contra hza'
    have haz : le a z := (hle.total a z).resolve_right hza'
    exact hno ⟨z, ⟨haz, hza'⟩, ⟨h, fun hbz => hzb (hle.antisymm z b h hbz)⟩⟩

/-- Paper: "Such swaps are local: `⪯^{ab}` differs from `⪯` on the pair `a, b` alone"

For a linear order `⪯` and elements `a, b` with `S(a, b)`: `x ⪯^{ab} y` holds if and only if
`x ⪯ y` and `(x, y)` is not `(a, b)`, or `(x, y)` is `(b, a)`.

Paper uses: none -/
theorem SwapDefinable.step1 {A : Type} (le : A → A → Prop) (a b : A) (hle : IsLinOrd le)
    (hab : succOf le a b) (x y : A) :
    swapped le a b x y ↔ (le x y ∧ ¬(x = a ∧ y = b)) ∨ (x = b ∧ y = a) := by
  have hne : a ≠ b := SwapDefinable.ne_of_succOf hle hab
  have hba : ¬le b a := hab.1.2
  classical
  unfold swapped
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b
    · subst hyb
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hba, hne]
    · by_cases hya : y = x
      · subst hya
        simp [Equiv.swap_apply_left, hle.refl, hne]
      · have h := (SwapDefinable.le_iff_of_ne hle hab hya hyb).1
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb, h, hyb, hne]
  · by_cases hxb : x = b
    · subst hxb
      by_cases hya : y = a
      · subst hya
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hab.1.1]
      · by_cases hyb : y = x
        · subst hyb
          simp [Equiv.swap_apply_right, hle.refl, hxa]
        · have h := (SwapDefinable.le_iff_of_ne hle hab hya hyb).1
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb, h, hya, hxa]
    · have hx := (SwapDefinable.le_iff_of_ne hle hab hxa hxb).2
      by_cases hya : y = a
      · subst hya
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb, hx, hxa, hxb]
      · by_cases hyb : y = b
        · subst hyb
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb, hx, hxa, hxb]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb,
            hxa, hxb]

/-- The swap of `a` and `b` carries the successor of `⪯^{ab}` to the successor of `⪯`. -/
theorem SwapDefinable.succOf_swapped {A : Type} [DecidableEq A] (le : A → A → Prop)
    (a b x y : A) :
    succOf (swapped le a b) x y ↔ succOf le (Equiv.swap a b x) (Equiv.swap a b y) := by
  have hsw : ∀ u v, swapped le a b u v ↔ le (Equiv.swap a b u) (Equiv.swap a b v) := by
    intro u v
    unfold swapped
    exact Iff.of_eq (by congr!)
  constructor
  · rintro ⟨⟨h1, h2⟩, hno⟩
    refine ⟨⟨(hsw x y).1 h1, fun h => h2 ((hsw y x).2 h)⟩, ?_⟩
    rintro ⟨z, ⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩
    refine hno ⟨Equiv.swap a b z, ⟨(hsw _ _).2 ?_, fun h => hz2 ?_⟩,
      ⟨(hsw _ _).2 ?_, fun h => hz4 ?_⟩⟩
    · rwa [Equiv.swap_apply_self]
    · have := (hsw _ _).1 h
      rwa [Equiv.swap_apply_self] at this
    · rwa [Equiv.swap_apply_self]
    · have := (hsw _ _).1 h
      rwa [Equiv.swap_apply_self] at this
  · rintro ⟨⟨h1, h2⟩, hno⟩
    refine ⟨⟨(hsw x y).2 h1, fun h => h2 ((hsw y x).1 h)⟩, ?_⟩
    rintro ⟨z, ⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩
    exact hno ⟨Equiv.swap a b z, ⟨(hsw _ _).1 hz1, fun h => hz2 ((hsw _ _).2 h)⟩,
      ⟨(hsw _ _).1 hz3, fun h => hz4 ((hsw _ _).2 h)⟩⟩

/-- No element is its own successor. -/
theorem SwapDefinable.not_succOf_self {A : Type} {le : A → A → Prop} (hle : IsLinOrd le)
    (u : A) : ¬succOf le u u := fun h => h.1.2 (hle.refl u)

/-- Paper: "and, writing `a⁻` for the predecessor of `a` and `b⁺` for the successor of `b` (if
they exist), `S^{ab}` replaces the pairs `(a⁻, a)`, `(a, b)`, `(b, b⁺)` of `S` by `(a⁻, b)`,
`(b, a)`, `(a, b⁺)`."

For a linear order `⪯` with successor `S` and elements `a, b` with `S(a, b)`: the pairs of the
successor `S^{ab}` of `⪯^{ab}` are the pairs of `S` other than `(a⁻, a)`, `(a, b)`, `(b, b⁺)`,
the pairs `(x, b)` with `S(x, a)`, the pair `(b, a)`, and the pairs `(a, y)` with `S(b, y)`.

Paper uses: none -/
theorem SwapDefinable.step2 {A : Type} (le : A → A → Prop) (a b : A) (hle : IsLinOrd le)
    (hab : succOf le a b) (x y : A) :
    succOf (swapped le a b) x y ↔
      (((succOf le x y ∧
            ((¬(succOf le x a ∧ y = a) ∧ ¬(x = a ∧ y = b)) ∧ ¬(x = b ∧ succOf le b y))) ∨
        (succOf le x a ∧ y = b)) ∨ (x = b ∧ y = a)) ∨ (x = a ∧ succOf le b y) := by
  classical
  have hne : a ≠ b := SwapDefinable.ne_of_succOf hle hab
  have hba : ¬succOf le b a := fun h => h.1.2 hab.1.1
  have hirr := SwapDefinable.not_succOf_self hle
  rw [SwapDefinable.succOf_swapped]
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b
    · subst hyb
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hba, hne, hirr]
    · by_cases hya : y = x
      · subst hya
        simp [Equiv.swap_apply_left, hne, hirr, hba]
      · have h : ¬succOf le x y := fun h =>
          hyb (FormulaFacts.succ_unique hle h hab)
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb, h, hyb, hne]
  · by_cases hxb : x = b
    · subst hxb
      by_cases hya : y = a
      · subst hya
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hab]
      · by_cases hyb : y = x
        · subst hyb
          simp [Equiv.swap_apply_right, hirr, hxa, hba]
        · have h : ¬succOf le a y := fun h =>
            hyb (FormulaFacts.succ_unique hle h hab)
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb, h, hya, hxa,
            hyb]
    · by_cases hya : y = a
      · subst hya
        have h : ¬succOf le x b := fun h =>
          hxa (FormulaFacts.pred_unique hle h hab)
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb, h, hxa, hxb, hne]
      · by_cases hyb : y = b
        · subst hyb
          have h : ¬succOf le x y := fun h =>
            hxa (FormulaFacts.pred_unique hle h hab)
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb, h, hxa, hxb, hya]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb,
            hxa, hxb, hya, hyb]

/-- Not in the paper: the pairs `(a⁻, a)`, `(a, b)`, `(b, b⁺)` are the only pairs of `S` that
contain `a` or `b`, so the pairs that `S^{ab}` keeps are those that contain neither, as the first
disjunct of `θ_S` writes them.

For a linear order `⪯` with successor `S` and elements `a, b` with `S(a, b)`: a pair of `S` is
none of `(a⁻, a)`, `(a, b)`, `(b, b⁺)` if and only if it contains neither `a` nor `b`.

Paper uses: none -/
theorem SwapDefinable.kept_pairs {A : Type} (le : A → A → Prop) (a b : A) (hle : IsLinOrd le)
    (hab : succOf le a b) (x y : A) :
    (succOf le x y ∧
        ((¬(succOf le x a ∧ y = a) ∧ ¬(x = a ∧ y = b)) ∧ ¬(x = b ∧ succOf le b y))) ↔
      (succOf le x y ∧ ((¬x = a ∧ ¬x = b) ∧ (¬y = a ∧ ¬y = b))) := by
  constructor
  · rintro ⟨h, ⟨h1, h2⟩, h3⟩
    refine ⟨h, ⟨fun hx => ?_, fun hx => ?_⟩, fun hy => ?_, fun hy => ?_⟩
    · subst hx
      exact h2 ⟨rfl, FormulaFacts.succ_unique hle h hab⟩
    · subst hx
      exact h3 ⟨rfl, h⟩
    · subst hy
      exact h1 ⟨h, rfl⟩
    · subst hy
      exact h2 ⟨FormulaFacts.pred_unique hle h hab, rfl⟩
  · rintro ⟨h, ⟨hxa, hxb⟩, hya, -⟩
    exact ⟨h, ⟨fun hh => hya hh.2, fun hh => hxa hh.1⟩, fun hh => hxb hh.1⟩

/--
---
conclusion: Lax238815.SwapDefinable.swap_definable
---
Swaps of neighbours are local: `⪯^{cd}` differs from `⪯` on the pair named by `c, d` alone,
and `S^{cd}` replaces three pairs of `S` by three others. The formulas `θ_⪯` and `θ_S` say
exactly this of the elements named by `c` and `d`.
-/
theorem SwapDefinable {ν κ A : Type} [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (c d : κ) :
    Ordered {OrdSym.le 1, OrdSym.succ 1} 𝔄 →
    𝔄.ord (.succ 1) (𝔄.const c) (𝔄.const d) →
    ∀ a b : A,
      (𝔄.Sat (asg a b) (thetaLe c d Term.x Term.y) ↔
        swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) a b) ∧
      (𝔄.Sat (asg a b) (thetaS c d Term.x Term.y) ↔
        succOf (swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d)) a b) := by
  intro hord hScd x y
  -- not in the paper: by the definition of an ordered structure, `⪯` is a linear order and
  -- `S` is its successor, so the elements named by `c, d` are neighbours of `⪯`
  have hlin : IsLinOrd (𝔄.ord (.le 1)) := hord.1 1 (Set.mem_insert _ _)
  have hsucc : 𝔄.ord (.succ 1) = succOf (𝔄.ord (.le 1)) := by
    obtain ⟨le, -, hS, hle⟩ := hord.2 1 (Set.mem_insert_of_mem _ rfl)
    rw [hS, hle (Set.mem_insert _ _)]
  have hcd : succOf (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) := hsucc ▸ hScd
  -- paper: "Such swaps are local: `⪯^{ab}` differs from `⪯` on the pair `a, b` alone,"
  have hle : swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) x y ↔
      (𝔄.ord (.le 1) x y ∧ ¬(x = 𝔄.const c ∧ y = 𝔄.const d)) ∨
        (x = 𝔄.const d ∧ y = 𝔄.const c) :=
    SwapDefinable.step1 (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) hlin hcd x y
  -- paper: "and, writing `a⁻` for the predecessor of `a` and `b⁺` for the successor of `b`
  -- (if they exist), `S^{ab}` replaces the pairs `(a⁻, a)`, `(a, b)`, `(b, b⁺)` of `S` by
  -- `(a⁻, b)`, `(b, a)`, `(a, b⁺)`."
  have hS : succOf (swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d)) x y ↔
      (((𝔄.ord (.succ 1) x y ∧
            ((¬x = 𝔄.const c ∧ ¬x = 𝔄.const d) ∧ (¬y = 𝔄.const c ∧ ¬y = 𝔄.const d))) ∨
          (𝔄.ord (.succ 1) x (𝔄.const c) ∧ y = 𝔄.const d)) ∨
          (x = 𝔄.const d ∧ y = 𝔄.const c)) ∨
        (x = 𝔄.const c ∧ 𝔄.ord (.succ 1) (𝔄.const d) y) := by
    rw [hsucc]
    -- not in the paper: the kept pairs of `S` are those containing neither `c` nor `d`
    have hkeep := SwapDefinable.kept_pairs (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) hlin hcd x y
    exact (SwapDefinable.step2 (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) hlin hcd x y).trans
      (or_congr_left (or_congr_left (or_congr_left hkeep)))
  -- paper: "Once fresh constants `c, d` name the elements `a, b`, both relations become
  -- definable by the following quantifier-free formulæ"
  -- under the assignment `x, y`, the formulas `θ_⪯` and `θ_S` read as the right-hand sides
  have hθle : 𝔄.Sat (asg x y) (thetaLe c d Term.x Term.y) ↔
      (𝔄.ord (.le 1) x y ∧ ¬(x = 𝔄.const c ∧ y = 𝔄.const d)) ∨
        (x = 𝔄.const d ∧ y = 𝔄.const c) := Iff.rfl
  have hθS : 𝔄.Sat (asg x y) (thetaS c d Term.x Term.y) ↔
      (((𝔄.ord (.succ 1) x y ∧
            ((¬x = 𝔄.const c ∧ ¬x = 𝔄.const d) ∧ (¬y = 𝔄.const c ∧ ¬y = 𝔄.const d))) ∨
          (𝔄.ord (.succ 1) x (𝔄.const c) ∧ y = 𝔄.const d)) ∨
          (x = 𝔄.const d ∧ y = 𝔄.const c)) ∨
        (x = 𝔄.const c ∧ 𝔄.ord (.succ 1) (𝔄.const d) y) := Iff.rfl
  -- paper: "In every ordered structure with `S(c, d)`, the formulæ `θ_⪯` and `θ_S` define
  -- `⪯^{cd}` and `S^{cd}`."
  exact ⟨hθle.trans hle.symm, hθS.trans hS.symm⟩

end Lax238815Proofs
