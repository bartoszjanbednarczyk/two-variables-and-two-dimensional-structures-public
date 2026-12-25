import Mathlib.Tactic
import Mathlib.Logic.Relation
import Lax238815.Tree
import Lax238815.PolynomialSize
import Lax238815Proofs.ConfigTreeFacts
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Models of the tree sentence contain an image of the configuration tree

The `N`-configuration tree `𝔄` satisfies `φ_tree`: the witnesses of its three conjuncts are the
cell `0^N`, the next cell, and the first cells of the two children. For a model `𝔅` of `φ_tree`
in which `↓⁺` is transitive, the map `h` is defined along the tree, by increasing depth and,
within a configuration, by increasing position: the image of `0^N` is a witness of the first
conjunct, the image of a next cell is a witness of the second conjunct, and the image of the
first cell of a child is a witness of the third one. Every image agrees with its cell on depth,
position and membership in `L`, so `h` preserves and reflects the unary predicates; and as
`↓⁺` of `𝔄` is the transitive closure of the pairs treated, `h` preserves `↓⁺`.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.TreeHom Lax238815.PolynomialSize

/-- The cell `0^N`: the first cell of the root configuration. -/
def Tree.root (N : ℕ) : Cell N :=
  ⟨[], List.replicate N false, Nat.two_pow_pos N, List.length_replicate⟩

/-- `b` is the next cell after `a`: it lies in the same configuration, and its position is
larger by one. -/
def Tree.IsNext {N : ℕ} (a b : Cell N) : Prop :=
  b.w = a.w ∧ b.position = a.position + 1

/-- `a` is the last cell `w·1^N` of its configuration `w`, and `b` is the first cell `wβ·0^N`
of the child `wβ` of `w`; the left child is the one with `β = 0`. -/
def Tree.IsChild {N : ℕ} (β : Bool) (a b : Cell N) : Prop :=
  b.w = a.w ++ [β] ∧ a.position = 2 ^ N - 1 ∧ b.position = 0

/-- The pairs of a cell and its next cell, and the pairs `(w·1^N, wβ·0^N)`. -/
def Tree.Link {N : ℕ} (a b : Cell N) : Prop :=
  Tree.IsNext a b ∨ ∃ β, Tree.IsChild β a b

/-- The invariant: the element `b` agrees with the cell `a` on depth, position, and membership
in `L`. That is, the depth of `a` is the number encoded at `b` by the bits `Dᵢ`, the position
of `a` is the number encoded at `b` by the bits `Cᵢ`, and `a` is in `L` if and only if `b`
is. -/
def Tree.Agrees (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B) (a : Cell N) (b : B) :
    Prop :=
  Encoded N Name.D 𝔅 b a.depth ∧ Encoded N Name.C 𝔅 b a.position ∧
    ((configTree N).rel .L [a] ↔ 𝔅.rel .L [b])

/-- What the first conjunct of `φ_tree` says of `𝔅`: some element encodes depth `0` and
position `0` and is not in `L`. -/
def Tree.RootCond (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B) : Prop :=
  ∃ b, Encoded N Name.D 𝔅 b 0 ∧ Encoded N Name.C 𝔅 b 0 ∧ ¬ 𝔅.rel .L [b]

/-- What the second conjunct of `φ_tree` says of `𝔅`: for every element `b` encoding depth `d`
and a position `p` other than `2^N - 1`, some `b'` with `b ↓⁺ b'` encodes depth `d` and
position `p + 1` and is in `L` if and only if `b` is. -/
def Tree.NextCond (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B) : Prop :=
  ∀ b d p, Encoded N Name.D 𝔅 b d → Encoded N Name.C 𝔅 b p → p ≠ 2 ^ N - 1 →
    ∃ b', 𝔅.rel .desc [b, b'] ∧ Encoded N Name.D 𝔅 b' d ∧ Encoded N Name.C 𝔅 b' (p + 1) ∧
      (𝔅.rel .L [b] ↔ 𝔅.rel .L [b'])

/-- What the third conjunct of `φ_tree` says of `𝔅`: for every element `b` encoding position
`2^N - 1` and a depth `d` other than `2^N - 1`, and for each `β ∈ {0, 1}`, some `b'` with
`b ↓⁺ b'` encodes depth `d + 1` and position `0` and is in `L` if and only if `β = 0`. -/
def Tree.ChildCond (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B) : Prop :=
  ∀ b d p, Encoded N Name.D 𝔅 b d → Encoded N Name.C 𝔅 b p → p = 2 ^ N - 1 → d ≠ 2 ^ N - 1 →
    ∀ β : Bool, ∃ b', 𝔅.rel .desc [b, b'] ∧ Encoded N Name.D 𝔅 b' (d + 1) ∧
      Encoded N Name.C 𝔅 b' 0 ∧ (𝔅.rel .L [b'] ↔ β = false)

/-- The cell `0^N` has position `0`. -/
theorem Tree.root_position (N : ℕ) : (Tree.root N).position = 0 := by
  show binValue (List.replicate N false) = 0
  induction N with
  | zero => rfl
  | succ N ih => rw [List.replicate_succ, ConfigTreeFacts.binValue_cons, ih]; simp

/-- The cell `0^N` is not in `L`. -/
theorem Tree.root_not_L (N : ℕ) : ¬ (configTree N).rel .L [Tree.root N] := by
  simp [configTree, Tree.root]

/-- An element encodes at most one number by the bits `B₀, …, B_{N-1}`. -/
theorem Tree.encoded_unique {N : ℕ} {A : Type} {Bn : ℕ → Name Empty}
    {𝔅 : Struct (Name Empty) Empty A} {a : A} {v v' : ℕ} (hv : Encoded N Bn 𝔅 a v)
    (hv' : Encoded N Bn 𝔅 a v') : v = v' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < N
  · have h1 := hv.2 (N - 1 - j) (by omega)
    have h2 := hv'.2 (N - 1 - j) (by omega)
    have hidx : N - 1 - (N - 1 - j) = j := by omega
    simp only [msbBit, hidx] at h1 h2
    cases hb : v.testBit j <;> cases hb' : v'.testBit j <;> simp_all
  · have hle : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv.1 hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv'.1 hle)]

/-- For every choice of `N` bits there is a number below `2^N` with these bits, most
significant first. -/
theorem Tree.bits_exist (N : ℕ) : ∀ f : ℕ → Prop,
    ∃ v, v < 2 ^ N ∧ ∀ i < N, f i ↔ v.testBit (N - 1 - i) = true := by
  induction N with
  | zero =>
    intro f
    exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    intro f
    obtain ⟨v, hv, hbits⟩ := ih (fun i => f (i + 1))
    by_cases h0 : f 0
    · refine ⟨2 ^ N + v, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      cases i with
      | zero =>
        have hidx : N + 1 - 1 - 0 = N := by omega
        rw [hidx, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hv]
        simpa using h0
      | succ i =>
        have hidx : N + 1 - 1 - (i + 1) = N - 1 - i := by omega
        rw [hidx, Nat.testBit_two_pow_add_gt (by omega)]
        exact hbits i (by omega)
    · refine ⟨v, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      cases i with
      | zero =>
        have hidx : N + 1 - 1 - 0 = N := by omega
        rw [hidx, Nat.testBit_lt_two_pow hv]
        simpa using h0
      | succ i =>
        have hidx : N + 1 - 1 - (i + 1) = N - 1 - i := by omega
        rw [hidx]
        exact hbits i (by omega)

/-- Every element encodes a number by the bits `B₀, …, B_{N-1}`. -/
theorem Tree.encoded_exists (N : ℕ) {A : Type} (Bn : ℕ → Name Empty)
    (𝔅 : Struct (Name Empty) Empty A) (a : A) : ∃ v, Encoded N Bn 𝔅 a v := by
  obtain ⟨v, hv, hbits⟩ := Tree.bits_exist N (fun i => 𝔅.rel (Bn i) [a])
  exact ⟨v, hv, hbits⟩

/-- The comparisons `B(s) = ℓ`, `B(s) = B(t)` and `B(t) = B(s) + 1`, read at the elements `a`
and `b` that the terms `s` and `t` denote, which encode the numbers `v` and `w`. -/
theorem Tree.express (N : ℕ) {A : Type} (𝔅 : Struct (Name Empty) Empty A) (Bn : ℕ → Name Empty)
    (hBn : Bn = Name.D ∨ Bn = Name.C) (g : Var → A) (s t : Term Empty) (a b : A)
    (ha : 𝔅.val g s = a) (hb : 𝔅.val g t = b) (v w : ℕ) (hv : Encoded N Bn 𝔅 a v)
    (hw : Encoded N Bn 𝔅 b w) :
    (∀ ℓ < 2 ^ N, 𝔅.Sat g (valEq N Bn ℓ s) ↔ v = ℓ) ∧
      (𝔅.Sat g (valSame N Bn s t) ↔ v = w) ∧ (𝔅.Sat g (valSucc N Bn s t) ↔ w = v + 1) := by
  subst ha
  subst hb
  have h := comparisons_express N Bn hBn 𝔅 g s t v w hv hw
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The truth of the atom `P(t)`, read at the element `a` that the term `t` denotes. -/
theorem Tree.sat_unary {A : Type} (𝔅 : Struct (Name Empty) Empty A) (g : Var → A)
    (P : Name Empty) (t : Term Empty) (a : A) (ha : 𝔅.val g t = a) :
    𝔅.Sat g (unary P t) ↔ 𝔅.rel P [a] := by
  subst ha
  exact Iff.rfl

/-- The truth of the atom `s ↓⁺ t`, read at the elements `a` and `b` that the terms `s` and `t`
denote. -/
theorem Tree.sat_desc {A : Type} (𝔅 : Struct (Name Empty) Empty A) (g : Var → A)
    (s t : Term Empty) (a b : A) (ha : 𝔅.val g s = a) (hb : 𝔅.val g t = b) :
    𝔅.Sat g (desc s t) ↔ 𝔅.rel .desc [a, b] := by
  subst ha
  subst hb
  exact Iff.rfl

/-- The first conjunct of `φ_tree` says that the first cell of the root configuration
exists. -/
theorem Tree.sat_phiRoot (N : ℕ) {A : Type} (𝔅 : Struct (Name Empty) Empty A) (g : Var → A) :
    𝔅.Sat g (phiRoot N) ↔ Tree.RootCond N 𝔅 := by
  have hx : ∀ a, 𝔅.val (Function.update g Var.x a) Term.x = a := fun a => by
    simp [Struct.val, Term.x]
  have h0 : 0 < 2 ^ N := Nat.two_pow_pos N
  constructor
  · rintro ⟨a, ⟨hD, hC⟩, hL⟩
    obtain ⟨d, hd⟩ := Tree.encoded_exists N Name.D 𝔅 a
    obtain ⟨p, hp⟩ := Tree.encoded_exists N Name.C 𝔅 a
    have eD := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.x Term.x a a (hx a) (hx a)
      d d hd hd).1 0 h0
    have eC := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.x a a (hx a) (hx a)
      p p hp hp).1 0 h0
    have hd0 : d = 0 := eD.mp hD
    have hp0 : p = 0 := eC.mp hC
    subst hd0
    subst hp0
    exact ⟨a, hd, hp, fun h => hL ((Tree.sat_unary 𝔅 _ Name.L Term.x a (hx a)).mpr h)⟩
  · rintro ⟨a, hd, hp, hL⟩
    have eD := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.x Term.x a a (hx a) (hx a)
      0 0 hd hd).1 0 h0
    have eC := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.x a a (hx a) (hx a)
      0 0 hp hp).1 0 h0
    exact ⟨a, ⟨eD.mpr rfl, eC.mpr rfl⟩, fun h =>
      hL ((Tree.sat_unary 𝔅 _ Name.L Term.x a (hx a)).mp h)⟩

/-- The second conjunct of `φ_tree` says that every cell but the last of its configuration has
a next cell. -/
theorem Tree.sat_phiNext (N : ℕ) {A : Type} (𝔅 : Struct (Name Empty) Empty A) (g : Var → A) :
    𝔅.Sat g (phiNext N) ↔ Tree.NextCond N 𝔅 := by
  have hx : ∀ a, 𝔅.val (Function.update g Var.x a) Term.x = a := fun a => by
    simp [Struct.val, Term.x]
  have hx' : ∀ a b, 𝔅.val (Function.update (Function.update g Var.x a) Var.y b) Term.x = a :=
    fun a b => by simp [Struct.val, Term.x]
  have hy' : ∀ a b, 𝔅.val (Function.update (Function.update g Var.x a) Var.y b) Term.y = b :=
    fun a b => by simp [Struct.val, Term.y]
  have hlast : 2 ^ N - 1 < 2 ^ N := Nat.sub_one_lt (Nat.two_pow_pos N).ne'
  constructor
  · intro h b d p hd hp hne
    have hb := (FormulaFacts.sat_imp 𝔅 _ _ _).mp (h b)
    have eC := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.x b b (hx b) (hx b)
      p p hp hp).1 (2 ^ N - 1) hlast
    obtain ⟨b', ⟨⟨hdesc, hsame⟩, hsucc⟩, hL⟩ := hb (fun hc => hne (eC.mp hc))
    obtain ⟨d', hd'⟩ := Tree.encoded_exists N Name.D 𝔅 b'
    obtain ⟨p', hp'⟩ := Tree.encoded_exists N Name.C 𝔅 b'
    have eD' := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.y Term.x b' b (hy' b b')
      (hx' b b') d' d hd' hd).2.1
    have eC' := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.y b b' (hx' b b')
      (hy' b b') p p' hp hp').2.2
    have hdd : d' = d := eD'.mp hsame
    have hpp : p' = p + 1 := eC'.mp hsucc
    subst hdd
    subst hpp
    refine ⟨b', (Tree.sat_desc 𝔅 _ Term.x Term.y b b' (hx' b b') (hy' b b')).mp hdesc,
      hd', hp', ?_⟩
    have hiff := (FormulaFacts.sat_iff 𝔅 _ _ _).mp hL
    rw [Tree.sat_unary 𝔅 _ Name.L Term.x b (hx' b b'),
      Tree.sat_unary 𝔅 _ Name.L Term.y b' (hy' b b')] at hiff
    exact hiff
  · intro h a
    rw [FormulaFacts.sat_imp]
    intro hneg
    obtain ⟨d, hd⟩ := Tree.encoded_exists N Name.D 𝔅 a
    obtain ⟨p, hp⟩ := Tree.encoded_exists N Name.C 𝔅 a
    have eC := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.x a a (hx a) (hx a)
      p p hp hp).1 (2 ^ N - 1) hlast
    obtain ⟨b', hdesc, hd', hp', hL⟩ := h a d p hd hp (fun hc => hneg (eC.mpr hc))
    have eD' := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.y Term.x b' a (hy' a b')
      (hx' a b') d d hd' hd).2.1
    have eC' := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.y a b' (hx' a b')
      (hy' a b') p (p + 1) hp hp').2.2
    refine ⟨b', ⟨⟨(Tree.sat_desc 𝔅 _ Term.x Term.y a b' (hx' a b') (hy' a b')).mpr hdesc,
      eD'.mpr rfl⟩, eC'.mpr rfl⟩, ?_⟩
    rw [FormulaFacts.sat_iff, Tree.sat_unary 𝔅 _ Name.L Term.x a (hx' a b'),
      Tree.sat_unary 𝔅 _ Name.L Term.y b' (hy' a b')]
    exact hL

/-- The formula `∃y (x ↓⁺ y ∧ D(y) = D(x) + 1 ∧ C(y) = 0 ∧ μ(y))`, read at an element `a`
that `x` denotes and that encodes depth `d`. -/
theorem Tree.sat_phiChild (N : ℕ) {A : Type} (𝔅 : Struct (Name Empty) Empty A) (g : Var → A)
    (a : A) (hga : g Var.x = a) (μ : Fm Empty) (d : ℕ) (hd : Encoded N Name.D 𝔅 a d) :
    𝔅.Sat g (phiChild N μ) ↔ ∃ b', 𝔅.rel .desc [a, b'] ∧ Encoded N Name.D 𝔅 b' (d + 1) ∧
      Encoded N Name.C 𝔅 b' 0 ∧ 𝔅.Sat (Function.update g Var.y b') μ := by
  have hx' : ∀ b, 𝔅.val (Function.update g Var.y b) Term.x = a := fun b => by
    simp [Struct.val, Term.x, hga]
  have hy' : ∀ b, 𝔅.val (Function.update g Var.y b) Term.y = b := fun b => by
    simp [Struct.val, Term.y]
  have h0 : 0 < 2 ^ N := Nat.two_pow_pos N
  constructor
  · rintro ⟨b', ⟨⟨hdesc, hsucc⟩, hzero⟩, hμ⟩
    obtain ⟨d', hd'⟩ := Tree.encoded_exists N Name.D 𝔅 b'
    obtain ⟨p', hp'⟩ := Tree.encoded_exists N Name.C 𝔅 b'
    have eD' := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.x Term.y a b' (hx' b') (hy' b')
      d d' hd hd').2.2
    have eC' := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.y Term.y b' b' (hy' b') (hy' b')
      p' p' hp' hp').1 0 h0
    have hdd : d' = d + 1 := eD'.mp hsucc
    have hpp : p' = 0 := eC'.mp hzero
    subst hdd
    subst hpp
    exact ⟨b', (Tree.sat_desc 𝔅 _ Term.x Term.y a b' (hx' b') (hy' b')).mp hdesc, hd', hp', hμ⟩
  · rintro ⟨b', hdesc, hd', hp', hμ⟩
    have eD' := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.x Term.y a b' (hx' b') (hy' b')
      d (d + 1) hd hd').2.2
    have eC' := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.y Term.y b' b' (hy' b') (hy' b')
      0 0 hp' hp').1 0 h0
    exact ⟨b', ⟨⟨(Tree.sat_desc 𝔅 _ Term.x Term.y a b' (hx' b') (hy' b')).mpr hdesc,
      eD'.mpr rfl⟩, eC'.mpr rfl⟩, hμ⟩

/-- The third conjunct of `φ_tree` says that below the last cell of every configuration of
depth less than `2^N - 1` lie the first cells of a left and of a right child. -/
theorem Tree.sat_phiChildren (N : ℕ) {A : Type} (𝔅 : Struct (Name Empty) Empty A)
    (g : Var → A) : 𝔅.Sat g (phiChildren N) ↔ Tree.ChildCond N 𝔅 := by
  have hx : ∀ a, 𝔅.val (Function.update g Var.x a) Term.x = a := fun a => by
    simp [Struct.val, Term.x]
  have hgx : ∀ a, Function.update g Var.x a Var.x = a := fun a => by simp
  have hy' : ∀ a b, 𝔅.val (Function.update (Function.update g Var.x a) Var.y b) Term.y = b :=
    fun a b => by simp [Struct.val, Term.y]
  have hlast : 2 ^ N - 1 < 2 ^ N := Nat.sub_one_lt (Nat.two_pow_pos N).ne'
  constructor
  · intro h b d p hd hp hpl hne β
    have hb := (FormulaFacts.sat_imp 𝔅 _ _ _).mp (h b)
    have eC := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.x b b (hx b) (hx b)
      p p hp hp).1 (2 ^ N - 1) hlast
    have eD := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.x Term.x b b (hx b) (hx b)
      d d hd hd).1 (2 ^ N - 1) hlast
    have hch := hb ⟨eC.mpr hpl, fun hc => hne (eD.mp hc)⟩
    cases β with
    | false =>
      obtain ⟨b', hdesc, hd', hp', hμ⟩ := (Tree.sat_phiChild N 𝔅 _ b (hgx b) _ d hd).mp hch.1
      have hL := (Tree.sat_unary 𝔅 _ Name.L Term.y b' (hy' b b')).mp hμ
      exact ⟨b', hdesc, hd', hp', ⟨fun _ => rfl, fun _ => hL⟩⟩
    | true =>
      obtain ⟨b', hdesc, hd', hp', hμ⟩ := (Tree.sat_phiChild N 𝔅 _ b (hgx b) _ d hd).mp hch.2
      have hL : ¬ 𝔅.rel .L [b'] := fun hL =>
        hμ ((Tree.sat_unary 𝔅 _ Name.L Term.y b' (hy' b b')).mpr hL)
      exact ⟨b', hdesc, hd', hp', ⟨fun h => absurd h hL, fun h => Bool.noConfusion h⟩⟩
  · intro h a
    rw [FormulaFacts.sat_imp]
    rintro ⟨hC, hD⟩
    obtain ⟨d, hd⟩ := Tree.encoded_exists N Name.D 𝔅 a
    obtain ⟨p, hp⟩ := Tree.encoded_exists N Name.C 𝔅 a
    have eC := (Tree.express N 𝔅 Name.C (Or.inr rfl) _ Term.x Term.x a a (hx a) (hx a)
      p p hp hp).1 (2 ^ N - 1) hlast
    have eD := (Tree.express N 𝔅 Name.D (Or.inl rfl) _ Term.x Term.x a a (hx a) (hx a)
      d d hd hd).1 (2 ^ N - 1) hlast
    have hpl : p = 2 ^ N - 1 := eC.mp hC
    have hne : d ≠ 2 ^ N - 1 := fun hc => hD (eD.mpr hc)
    obtain ⟨b0, hdesc0, hd0, hp0, hL0⟩ := h a d p hd hp hpl hne false
    obtain ⟨b1, hdesc1, hd1, hp1, hL1⟩ := h a d p hd hp hpl hne true
    exact ⟨(Tree.sat_phiChild N 𝔅 _ a (hgx a) _ d hd).mpr ⟨b0, hdesc0, hd0, hp0,
        (Tree.sat_unary 𝔅 _ Name.L Term.y b0 (hy' a b0)).mpr (hL0.mpr rfl)⟩,
      (Tree.sat_phiChild N 𝔅 _ a (hgx a) _ d hd).mpr ⟨b1, hdesc1, hd1, hp1, fun hL =>
        Bool.noConfusion (hL1.mp ((Tree.sat_unary 𝔅 _ Name.L Term.y b1 (hy' a b1)).mp hL))⟩⟩

/-- Not in the paper: the paper reads the conjuncts of `φ_tree` by what their comparisons are
named for. The `Paper uses` entry is a reading: the paper's proof does not cite the claim, made
in the paragraph on navigation of Appendix B, that the comparison formulas express the
comparisons, but rests on it.

A non-empty structure satisfies `φ_tree` if and only if it satisfies what the three conjuncts
say.

Paper uses: Lax238815.PolynomialSize.comparisons_express -/
theorem Tree.conjuncts (N : ℕ) {B : Type} [Nonempty B] (𝔅 : Struct (Name Empty) Empty B) :
    𝔅.Models (phiTree N) ↔ Tree.RootCond N 𝔅 ∧ Tree.NextCond N 𝔅 ∧ Tree.ChildCond N 𝔅 := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h (fun _ => b₀)
    exact ⟨(Tree.sat_phiRoot N 𝔅 _).mp h1, (Tree.sat_phiNext N 𝔅 _).mp h2,
      (Tree.sat_phiChildren N 𝔅 _).mp h3⟩
  · rintro ⟨h1, h2, h3⟩ g
    exact ⟨⟨(Tree.sat_phiRoot N 𝔅 g).mpr h1, (Tree.sat_phiNext N 𝔅 g).mpr h2⟩,
      (Tree.sat_phiChildren N 𝔅 g).mpr h3⟩

/-- Paper: "The conjuncts of `φ_tree` hold in `𝔄` by Definition 5.2, with witnesses `0^N`,"

The cell `0^N` witnesses the first conjunct in the configuration tree: it encodes depth `0` and
position `0` and is not in `L`.

Paper uses: none -/
theorem Tree.step1 (N : ℕ) :
    Encoded N Name.D (configTree N) (Tree.root N) 0 ∧
      Encoded N Name.C (configTree N) (Tree.root N) 0 ∧
      ¬ (configTree N).rel .L [Tree.root N] := by
  refine ⟨ConfigTreeFacts.encoded_depth (Tree.root N), ?_, Tree.root_not_L N⟩
  have h := ConfigTreeFacts.encoded_position (Tree.root N)
  rwa [Tree.root_position] at h

/-- Paper: "the next cell,"

The next cell witnesses the second conjunct in the configuration tree: a cell `c` of depth `d`
and of a position `p` other than `2^N - 1` has a next cell `c'`, and `c ↓⁺ c'`, the cell `c'`
has depth `d` and position `p + 1`, and it is in `L` if and only if `c` is.

Paper uses: none -/
theorem Tree.step2 (N : ℕ) (c : Cell N) (d p : ℕ) (hd : Encoded N Name.D (configTree N) c d)
    (hp : Encoded N Name.C (configTree N) c p) (hne : p ≠ 2 ^ N - 1) :
    ∃ c', Tree.IsNext c c' ∧ ((configTree N).rel .desc [c, c'] ∧
      Encoded N Name.D (configTree N) c' d ∧ Encoded N Name.C (configTree N) c' (p + 1) ∧
      ((configTree N).rel .L [c] ↔ (configTree N).rel .L [c'])) := by
  have hd' : d = c.depth := Tree.encoded_unique hd (ConfigTreeFacts.encoded_depth c)
  have hp' : p = c.position := Tree.encoded_unique hp (ConfigTreeFacts.encoded_position c)
  subst hd'
  subst hp'
  have hlt := ConfigTreeFacts.position_lt c
  obtain ⟨c', hw, hpos⟩ := ConfigTreeFacts.exists_cell c.w c.hw (c.position + 1) (by omega)
  refine ⟨c', ⟨hw, hpos⟩, (ConfigTreeFacts.desc_iff c c').mpr (Or.inr ⟨hw.symm, by omega⟩),
    ?_, ?_, ?_⟩
  · have h := ConfigTreeFacts.encoded_depth c'
    have hdep : c'.depth = c.depth := congrArg List.length hw
    rwa [hdep] at h
  · have h := ConfigTreeFacts.encoded_position c'
    rwa [hpos] at h
  · show c.w.getLast? = some false ↔ c'.w.getLast? = some false
    rw [hw]

/-- Paper: "and the first cells `w0·0^N` and `w1·0^N` of the children of `w` for the last cell
`w·1^N`, respectively."

The first cells of the children witness the third conjunct in the configuration tree: for a
cell `c` of position `2^N - 1` and of a depth `d` other than `2^N - 1`, and for each
`β ∈ {0, 1}`, there is the first cell `c'` of the child `wβ` of the configuration `w` of `c`,
and `c ↓⁺ c'`, the cell `c'` has depth `d + 1` and position `0`, and it is in `L` if and only if
`β = 0`.

Paper uses: none -/
theorem Tree.step3 (N : ℕ) (c : Cell N) (d p : ℕ) (hd : Encoded N Name.D (configTree N) c d)
    (hp : Encoded N Name.C (configTree N) c p) (hlast : p = 2 ^ N - 1) (hne : d ≠ 2 ^ N - 1)
    (β : Bool) :
    ∃ c', Tree.IsChild β c c' ∧ ((configTree N).rel .desc [c, c'] ∧
      Encoded N Name.D (configTree N) c' (d + 1) ∧ Encoded N Name.C (configTree N) c' 0 ∧
      ((configTree N).rel .L [c'] ↔ β = false)) := by
  have hd' : d = c.depth := Tree.encoded_unique hd (ConfigTreeFacts.encoded_depth c)
  have hp' : p = c.position := Tree.encoded_unique hp (ConfigTreeFacts.encoded_position c)
  subst hd'
  subst hp'
  have hdlt : c.w.length < 2 ^ N := c.hw
  have hdep0 : c.depth = c.w.length := rfl
  have hlen : (c.w ++ [β]).length < 2 ^ N := by
    rw [List.length_append, List.length_singleton]
    omega
  obtain ⟨c', hw, hpos⟩ := ConfigTreeFacts.exists_cell (c.w ++ [β]) hlen 0 (Nat.two_pow_pos N)
  have hne' : c.w ≠ c'.w := by
    intro h
    have h' := congrArg List.length h
    rw [hw, List.length_append, List.length_singleton] at h'
    omega
  have hpre : c.w <+: c'.w := by
    rw [hw]
    exact List.prefix_append _ _
  refine ⟨c', ⟨hw, hlast, hpos⟩, (ConfigTreeFacts.desc_iff c c').mpr (Or.inl ⟨hpre, hne'⟩),
    ?_, ?_, ?_⟩
  · have h := ConfigTreeFacts.encoded_depth c'
    have hdep : c'.depth = c.depth + 1 := by
      show c'.w.length = c.w.length + 1
      rw [hw, List.length_append, List.length_singleton]
    rwa [hdep] at h
  · have h := ConfigTreeFacts.encoded_position c'
    rwa [hpos] at h
  · show c'.w.getLast? = some false ↔ β = false
    rw [hw, List.getLast?_concat]
    simp

/--
---
conclusion: Lax238815.Tree.tree_models
assumptions:
  - Lax238815.PolynomialSize.comparisons_express
---
Each of the three conjuncts of `φ_tree` holds in the configuration tree by its definition: the
witnesses are the cell `0^N`, the next cell, and the first cells of the two children.
The assumption `comparisons_express` is a reading: the paper's proof uses it without citing it.
-/
theorem Tree.tree_models (N : ℕ) : (configTree N).Models (phiTree N) := by
  -- not in the paper: the domain of the configuration tree is non-empty
  have hne : Nonempty (Cell N) := ⟨Tree.root N⟩
  -- paper: "The conjuncts of `φ_tree` hold in `𝔄` by Definition 5.2, with witnesses `0^N`,"
  have h1 : Tree.RootCond N (configTree N) := ⟨Tree.root N, Tree.step1 N⟩
  -- paper: "the next cell,"
  have h2 : Tree.NextCond N (configTree N) := fun c d p hd hp hne =>
    (Tree.step2 N c d p hd hp hne).imp fun _ hc' => hc'.2
  -- paper: "and the first cells `w0·0^N` and `w1·0^N` of the children of `w` for the last cell
  -- `w·1^N`, respectively."
  have h3 : Tree.ChildCond N (configTree N) := fun c d p hd hp hlast hne β =>
    (Tree.step3 N c d p hd hp hlast hne β).imp fun _ hc' => hc'.2
  -- not in the paper: the comparisons in the conjuncts express what they are named for; so the
  -- conjuncts hold
  exact (@Tree.conjuncts N (Cell N) hne (configTree N)).mpr ⟨h1, h2, h3⟩

/-- Along a pair of a cell and its next cell, or of a last cell and the first cell of a child,
the cells advance in the order by depth and, within a depth, by position. -/
theorem Tree.link_measure {N : ℕ} {a b : Cell N} (h : Tree.Link a b) :
    a.depth * 2 ^ N + a.position < b.depth * 2 ^ N + b.position := by
  have hlt := ConfigTreeFacts.position_lt a
  rcases h with ⟨hw, hpos⟩ | ⟨β, hw, -, hpos⟩
  · have hdep : b.depth = a.depth := congrArg List.length hw
    rw [hdep, hpos]
    omega
  · have hdep : b.depth = a.depth + 1 := by
      show b.w.length = a.w.length + 1
      rw [hw, List.length_append, List.length_singleton]
    rw [hdep, hpos, Nat.add_mul]
    omega

/-- The order by depth and position is well-founded on these pairs. -/
theorem Tree.link_wf (N : ℕ) : WellFounded (Tree.Link (N := N)) :=
  Subrelation.wf (fun h => Tree.link_measure h)
    (InvImage.wf (fun c : Cell N => c.depth * 2 ^ N + c.position) Nat.lt_wfRel.wf)

/-- A cell is the next cell of at most one cell, or the first cell of a child of at most one
configuration. -/
theorem Tree.link_unique {N : ℕ} {a a₂ c : Cell N} (h : Tree.Link a c) (h₂ : Tree.Link a₂ c) :
    a = a₂ := by
  rcases h with ⟨hw, hpos⟩ | ⟨β, hw, hlast, hpos⟩ <;>
    rcases h₂ with ⟨hw₂, hpos₂⟩ | ⟨β₂, hw₂, hlast₂, hpos₂⟩
  · exact ConfigTreeFacts.cell_ext _ _ (hw.symm.trans hw₂) (by omega)
  · omega
  · omega
  · have h := hw.symm.trans hw₂
    exact ConfigTreeFacts.cell_ext _ _ (List.append_inj' h rfl).1 (hlast.trans hlast₂.symm)

/-- The cell `0^N` is neither a next cell nor the first cell of a child. -/
theorem Tree.root_no_link (N : ℕ) (a : Cell N) : ¬ Tree.Link a (Tree.root N) := by
  intro h
  have hm := Tree.link_measure h
  have hpos := Tree.root_position N
  have hdep : (Tree.root N).depth = 0 := rfl
  rw [hpos, hdep] at hm
  omega

/-- Every cell other than `0^N` is the next cell after some cell, or the first cell of a child
of some configuration. -/
theorem Tree.eq_root_or_link {N : ℕ} (c : Cell N) : c = Tree.root N ∨ ∃ a, Tree.Link a c := by
  have hlt := ConfigTreeFacts.position_lt c
  by_cases hp : c.position = 0
  · rcases List.eq_nil_or_concat c.w with hnil | ⟨l, β, hl⟩
    · exact Or.inl (ConfigTreeFacts.cell_ext _ _ hnil (hp.trans (Tree.root_position N).symm))
    · rw [List.concat_eq_append] at hl
      have hlen : l.length < 2 ^ N := by
        have h := c.hw
        rw [hl, List.length_append, List.length_singleton] at h
        omega
      obtain ⟨a, hw, hpos⟩ := ConfigTreeFacts.exists_cell l hlen (2 ^ N - 1) (by omega)
      exact Or.inr ⟨a, Or.inr ⟨β, by rw [hw]; exact hl, hpos, hp⟩⟩
  · obtain ⟨a, hw, hpos⟩ := ConfigTreeFacts.exists_cell c.w c.hw (c.position - 1) (by omega)
    exact Or.inr ⟨a, Or.inl ⟨hw.symm, by omega⟩⟩

/-- Paper: "We define `h` by increasing depth and, within a configuration, by increasing
position, maintaining that `h(ww')` agrees with `ww'` on depth, position, and membership
in `L`."

The definition of `h` along the tree. Suppose that some element agrees with the cell `0^N`,
that for every element `b` agreeing with a cell `a` and for the next cell `a'` after `a`
some `b'` with `b ↓⁺ b'` agrees with `a'`, and the same for the last cell `a` of a
configuration and the first cell `a'` of each of its children. Then there is a map `h` from
the cells to `B` such that every `h(a)` agrees with `a`, and `h(a) ↓⁺ h(a')` whenever `a'`
is the next cell after `a`, or `a` is the last cell of a configuration and `a'` the first cell
of one of its children.

Paper uses: none -/
theorem Tree.step4 (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B)
    (hroot : ∃ b, Tree.Agrees N 𝔅 (Tree.root N) b)
    (hnext : ∀ a a' b, Tree.IsNext a a' → Tree.Agrees N 𝔅 a b →
      ∃ b', 𝔅.rel .desc [b, b'] ∧ Tree.Agrees N 𝔅 a' b')
    (hchild : ∀ β a a' b, Tree.IsChild β a a' → Tree.Agrees N 𝔅 a b →
      ∃ b', 𝔅.rel .desc [b, b'] ∧ Tree.Agrees N 𝔅 a' b') :
    ∃ h : Cell N → B, (∀ a, Tree.Agrees N 𝔅 a (h a)) ∧
      (∀ a a', Tree.IsNext a a' → 𝔅.rel .desc [h a, h a']) ∧
      (∀ β a a', Tree.IsChild β a a' → 𝔅.rel .desc [h a, h a']) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hroot
  have hstep : ∀ a a' b, Tree.Link a a' → Tree.Agrees N 𝔅 a b →
      ∃ b', 𝔅.rel .desc [b, b'] ∧ Tree.Agrees N 𝔅 a' b' := by
    intro a a' b hl hab
    rcases hl with hl | ⟨β, hl⟩
    · exact hnext a a' b hl hab
    · exact hchild β a a' b hl hab
  have hne : Nonempty B := ⟨b₀⟩
  let F : ∀ c : Cell N, (∀ a, Tree.Link a c → B) → B := fun c rec =>
    if hex : ∃ a, Tree.Link a c then
      Classical.epsilon fun b' =>
        𝔅.rel .desc [rec hex.choose hex.choose_spec, b'] ∧ Tree.Agrees N 𝔅 c b'
    else b₀
  let h : Cell N → B := (Tree.link_wf N).fix F
  have hval : ∀ c (hex : ∃ a, Tree.Link a c), h c = Classical.epsilon fun b' =>
      𝔅.rel .desc [h hex.choose, b'] ∧ Tree.Agrees N 𝔅 c b' := by
    intro c hex
    show (Tree.link_wf N).fix F c = _
    rw [WellFounded.fix_eq]
    exact dif_pos hex
  have hval₀ : h (Tree.root N) = b₀ := by
    show (Tree.link_wf N).fix F (Tree.root N) = _
    rw [WellFounded.fix_eq]
    exact dif_neg (fun hex => hex.elim (Tree.root_no_link N))
  have key : ∀ c, Tree.Agrees N 𝔅 c (h c) ∧
      ∀ a, Tree.Link a c → 𝔅.rel .desc [h a, h c] := by
    intro c
    refine (Tree.link_wf N).induction (C := fun c => Tree.Agrees N 𝔅 c (h c) ∧
      ∀ a, Tree.Link a c → 𝔅.rel .desc [h a, h c]) c ?_
    intro c ih
    rcases Tree.eq_root_or_link c with hc | hex
    · subst hc
      rw [hval₀]
      exact ⟨hb₀, fun a ha => absurd ha (Tree.root_no_link N a)⟩
    · have hspec := Classical.epsilon_spec
        (hstep hex.choose c (h hex.choose) hex.choose_spec (ih hex.choose hex.choose_spec).1)
      rw [← hval c hex] at hspec
      refine ⟨hspec.2, fun a ha => ?_⟩
      rw [Tree.link_unique ha hex.choose_spec]
      exact hspec.1
  exact ⟨h, fun a => (key a).1, fun a a' hl => (key a').2 a (Or.inl hl),
    fun β a a' hl => (key a').2 a (Or.inr ⟨β, hl⟩)⟩

/-- Paper: "Let `h(0^N)` be a witness of the first conjunct."

A witness of the first conjunct agrees with the cell `0^N`.

That the witness agrees with `0^N` is the case of `0^N` of the sentence "The invariant is
maintained", which the paper leaves without a reason.

Paper uses: none -/
theorem Tree.step5 (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B)
    (hB1 : Tree.RootCond N 𝔅) : ∃ b, Tree.Agrees N 𝔅 (Tree.root N) b := by
  obtain ⟨b, hD, hC, hL⟩ := hB1
  refine ⟨b, hD, ?_, ⟨fun h => absurd h (Tree.root_not_L N), fun h => absurd h hL⟩⟩
  rw [Tree.root_position]
  exact hC

/-- Paper: "As the image of the next cell after `ww'`, for `w' ≠ 1^N`, we take a witness of the
second conjunct for `h(ww')`;"

If `b` agrees with a cell `a`, and `a'` is the next cell after `a`, then a witness `b'` of the
second conjunct for `b` satisfies `b ↓⁺ b'` and agrees with `a'`.

That the witness agrees with `a'` is the case of next cells of the sentence "The invariant is
maintained", which the paper leaves without a reason.

Paper uses: none -/
theorem Tree.step6 (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B)
    (hB2 : Tree.NextCond N 𝔅) (a a' : Cell N) (b : B) (hnext : Tree.IsNext a a')
    (hab : Tree.Agrees N 𝔅 a b) : ∃ b', 𝔅.rel .desc [b, b'] ∧ Tree.Agrees N 𝔅 a' b' := by
  obtain ⟨hD, hC, hL⟩ := hab
  obtain ⟨hw, hpos⟩ := hnext
  have hlt := ConfigTreeFacts.position_lt a'
  obtain ⟨b', hdesc, hD', hC', hL'⟩ := hB2 b a.depth a.position hD hC (by omega)
  have hdep : a'.depth = a.depth := congrArg List.length hw
  have hLa : (configTree N).rel .L [a'] ↔ (configTree N).rel .L [a] := by
    show a'.w.getLast? = some false ↔ a.w.getLast? = some false
    rw [hw]
  refine ⟨b', hdesc, ?_, ?_, hLa.trans (hL.trans hL')⟩
  · rw [hdep]
    exact hD'
  · rw [hpos]
    exact hC'

/-- Paper: "as the image of `wb·0^N`, for `b ∈ {0,1}`, a witness of the third conjunct for
`h(w·1^N)` and `b`."

If `b` agrees with the last cell `a` of a configuration, and `a'` is the first cell of its
child `β`, then a witness `b'` of the third conjunct for `b` and `β` satisfies `b ↓⁺ b'`,
encodes the depth and the position of `a'`, and is in `L` if and only if `β = 0`.

That the witness encodes the depth and the position of `a'` is part of the case of children of
the sentence "The invariant is maintained"; its part on `L` is the next step.

Paper uses: none -/
theorem Tree.step7 (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B)
    (hB3 : Tree.ChildCond N 𝔅) (β : Bool) (a a' : Cell N) (b : B)
    (hchild : Tree.IsChild β a a') (hab : Tree.Agrees N 𝔅 a b) :
    ∃ b', 𝔅.rel .desc [b, b'] ∧ Encoded N Name.D 𝔅 b' a'.depth ∧
      Encoded N Name.C 𝔅 b' a'.position ∧ (𝔅.rel .L [b'] ↔ β = false) := by
  obtain ⟨hD, hC, -⟩ := hab
  obtain ⟨hw, hlast, hpos⟩ := hchild
  have hlen : a'.w.length < 2 ^ N := a'.hw
  have hdep : a'.depth = a.depth + 1 := by
    show a'.w.length = a.w.length + 1
    rw [hw, List.length_append, List.length_singleton]
  have hdep' : a'.depth = a'.w.length := rfl
  obtain ⟨b', hdesc, hD', hC', hL'⟩ := hB3 b a.depth a.position hD hC hlast (by omega) β
  refine ⟨b', hdesc, ?_, ?_, hL'⟩
  · rw [hdep]
    exact hD'
  · rw [hpos]
    exact hC'

/-- Paper: "The invariant is maintained since `wb·0^N ∈ L^𝔄` if and only if `b = 0`."

The first cell of the child `β` of a configuration is in `L` if and only if `β = 0`.

Paper uses: none -/
theorem Tree.step8 (N : ℕ) (β : Bool) (a a' : Cell N) (hchild : Tree.IsChild β a a') :
    (configTree N).rel .L [a'] ↔ β = false := by
  obtain ⟨hw, -, -⟩ := hchild
  show a'.w.getLast? = some false ↔ β = false
  rw [hw, List.getLast?_concat]
  simp

/-- Paper: "As the `Dᵢ` and `Cᵢ` encode depths and positions exactly, the invariant means that
`h` preserves and reflects all unary predicates."

If `b` agrees with the cell `a`, then `a` and `b` satisfy the same unary predicates of `σ_enc`.

Paper uses: none -/
theorem Tree.step9 (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B) (a : Cell N) (b : B)
    (hab : Tree.Agrees N 𝔅 a b) (P : Name Empty) (hP : IsEncUnary N P) :
    (configTree N).rel P [a] ↔ 𝔅.rel P [b] := by
  obtain ⟨hD, hC, hL⟩ := hab
  cases P with
  | D i => exact ⟨fun h => (hD.2 i hP).mpr h.2, fun h => ⟨hP, (hD.2 i hP).mp h⟩⟩
  | C i => exact ⟨fun h => (hC.2 i hP).mpr h.2, fun h => ⟨hP, (hC.2 i hP).mp h⟩⟩
  | L => exact hL
  | desc => exact hP.elim
  | aux p => exact hP.elim

/-- The pairs of a cell and its next cell, and of a last cell and the first cell of a child,
are in `↓⁺`. -/
theorem Tree.link_desc {N : ℕ} {a b : Cell N} (h : Tree.Link a b) :
    (configTree N).rel .desc [a, b] := by
  rw [ConfigTreeFacts.desc_iff]
  rcases h with ⟨hw, hpos⟩ | ⟨β, hw, -, -⟩
  · exact Or.inr ⟨hw.symm, by omega⟩
  · refine Or.inl ⟨by rw [hw]; exact List.prefix_append _ _, fun h => ?_⟩
    have h' := congrArg List.length h
    rw [hw, List.length_append, List.length_singleton] at h'
    omega

/-- Within a configuration, a cell of a larger position is reached through next cells. -/
theorem Tree.reach_same {N : ℕ} : ∀ (k : ℕ) (a b : Cell N), b.w = a.w →
    b.position = a.position + k → Relation.ReflTransGen Tree.Link a b := by
  intro k
  induction k with
  | zero =>
    intro a b hw hpos
    have h : b = a := ConfigTreeFacts.cell_ext _ _ hw hpos
    subst h
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro a b hw hpos
    have hlt := ConfigTreeFacts.position_lt b
    obtain ⟨m, hmw, hmpos⟩ := ConfigTreeFacts.exists_cell a.w a.hw (a.position + 1) (by omega)
    exact Relation.ReflTransGen.head (Or.inl ⟨hmw, hmpos⟩)
      (ih m b (hw.trans hmw.symm) (by omega))

/-- A cell of a configuration `wt` is reached from every cell of the configuration `w`, and if
`t` is empty, from the cells of `w` of a position that is not larger: through next cells to the
last cell, to the first cell of a child, and so on. -/
theorem Tree.reach {N : ℕ} : ∀ (t : List Bool) (a b : Cell N), b.w = a.w ++ t →
    (t = [] → a.position ≤ b.position) → Relation.ReflTransGen Tree.Link a b := by
  intro t
  induction t with
  | nil =>
    intro a b hw hpos
    have hle := hpos rfl
    exact Tree.reach_same (b.position - a.position) a b (by simpa using hw) (by omega)
  | cons β t ih =>
    intro a b hw _
    have hlt := ConfigTreeFacts.position_lt a
    have hlen : (a.w ++ [β]).length < 2 ^ N := by
      have h := b.hw
      rw [hw, List.length_append, List.length_cons] at h
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨l, hlw, hlpos⟩ := ConfigTreeFacts.exists_cell a.w a.hw (2 ^ N - 1) (by omega)
    obtain ⟨f, hfw, hfpos⟩ := ConfigTreeFacts.exists_cell (a.w ++ [β]) hlen 0 (Nat.two_pow_pos N)
    have h1 : Relation.ReflTransGen Tree.Link a l :=
      Tree.reach_same (2 ^ N - 1 - a.position) a l hlw (by omega)
    have h2 : Tree.Link l f := Or.inr ⟨β, by rw [hfw, hlw], hlpos, hfpos⟩
    have h3 : Relation.ReflTransGen Tree.Link f b :=
      ih f b (by rw [hw, hfw]; simp) (fun _ => by omega)
    exact h1.trans (Relation.ReflTransGen.head h2 h3)

/-- Paper: "Finally, `↓⁺^𝔄` is the transitive closure of the pairs of a cell and its next cell,
and of all `(w·1^N, wb·0^N)`."

In the configuration tree, `a ↓⁺ b` holds if and only if `b` is reached from `a` by a non-empty
chain of such pairs.

The paper states this without proof. The evident argument, from Definition 5.2: every such pair
is in `↓⁺`, which is transitive; conversely, next cells lead from a cell to every later cell of
its configuration, and the pairs `(w·1^N, wβ·0^N)` lead from a configuration down to each
configuration below it.

Paper uses: none -/
theorem Tree.step10 (N : ℕ) (a b : Cell N) :
    (configTree N).rel .desc [a, b] ↔ Relation.TransGen Tree.Link a b := by
  constructor
  · intro hab
    have hne : b ≠ a := by
      intro h
      subst h
      rcases (ConfigTreeFacts.desc_iff _ _).mp hab with ⟨-, hne⟩ | ⟨-, hlt⟩
      · exact hne rfl
      · omega
    have hreach : Relation.ReflTransGen Tree.Link a b := by
      rcases (ConfigTreeFacts.desc_iff a b).mp hab with ⟨⟨t, ht⟩, hne'⟩ | ⟨hw, hlt⟩
      · exact Tree.reach t a b ht.symm
          (fun h => absurd (by rw [← ht, h, List.append_nil]) hne')
      · exact Tree.reach [] a b (by rw [List.append_nil]; exact hw.symm) (fun _ => by omega)
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hreach).resolve_left hne
  · intro hab
    induction hab with
    | single hl => exact Tree.link_desc hl
    | tail _ hl ih => exact ConfigTreeFacts.desc_trans ih (Tree.link_desc hl)

/--
---
conclusion: Lax238815.Tree.tree_hom
assumptions:
  - Lax238815.PolynomialSize.comparisons_express
---
The map `h` is defined along the configuration tree, by increasing depth and, within a
configuration, by increasing position, from witnesses of the three conjuncts of `φ_tree`, so
that every image agrees with its cell on depth, position and membership in `L`. Hence `h`
preserves and reflects the unary predicates. As `↓⁺` of the configuration tree is the transitive
closure of the pairs treated, and `h` maps these pairs into the transitive relation `↓⁺` of
`𝔅`, it preserves `↓⁺`.
The assumption `comparisons_express` is a reading: the paper's proof uses it without citing it.
-/
theorem Tree (N : ℕ) {B : Type} [_hfin : Finite B] [Nonempty B]
    (𝔅 : Struct (Name Empty) Empty B) :
    𝔅.Models (phiTree N) →
    (∀ a b c, 𝔅.rel .desc [a, b] → 𝔅.rel .desc [b, c] → 𝔅.rel .desc [a, c]) →
    ∃ h : Cell N → B, IsTreeHom N 𝔅 h := by
  -- paper: "Now let `𝔅 ⊨ φ_tree` with `↓⁺^𝔅` transitive."
  intro hB hT
  -- not in the paper: the comparisons in the conjuncts express what they are named for
  have hconj : Lax238815Proofs.Tree.RootCond N 𝔅 ∧ Lax238815Proofs.Tree.NextCond N 𝔅 ∧
      Lax238815Proofs.Tree.ChildCond N 𝔅 := (Lax238815Proofs.Tree.conjuncts N 𝔅).mp hB
  -- paper: "We define `h` by increasing depth and, within a configuration, by increasing
  -- position, maintaining that `h(ww')` agrees with `ww'` on depth, position, and membership
  -- in `L`."
  have hdef := Lax238815Proofs.Tree.step4 N 𝔅
  -- paper: "Let `h(0^N)` be a witness of the first conjunct."
  have hroot : ∃ b, Lax238815Proofs.Tree.Agrees N 𝔅 (Lax238815Proofs.Tree.root N) b :=
    Lax238815Proofs.Tree.step5 N 𝔅 hconj.1
  -- paper: "As the image of the next cell after `ww'`, for `w' ≠ 1^N`, we take a witness of
  -- the second conjunct for `h(ww')`;"
  have hnext : ∀ a a' b, Lax238815Proofs.Tree.IsNext a a' →
      Lax238815Proofs.Tree.Agrees N 𝔅 a b →
      ∃ b', 𝔅.rel .desc [b, b'] ∧ Lax238815Proofs.Tree.Agrees N 𝔅 a' b' :=
    fun a a' b => Lax238815Proofs.Tree.step6 N 𝔅 hconj.2.1 a a' b
  -- paper: "as the image of `wb·0^N`, for `b ∈ {0,1}`, a witness of the third conjunct for
  -- `h(w·1^N)` and `b`."
  have hwit : ∀ β a a' b, Lax238815Proofs.Tree.IsChild β a a' →
      Lax238815Proofs.Tree.Agrees N 𝔅 a b →
      ∃ b', 𝔅.rel .desc [b, b'] ∧ Encoded N Name.D 𝔅 b' a'.depth ∧
        Encoded N Name.C 𝔅 b' a'.position ∧ (𝔅.rel .L [b'] ↔ β = false) :=
    fun β a a' b => Lax238815Proofs.Tree.step7 N 𝔅 hconj.2.2 β a a' b
  -- paper: "The invariant is maintained since `wb·0^N ∈ L^𝔄` if and only if `b = 0`."
  have hL : ∀ β a a', Lax238815Proofs.Tree.IsChild β a a' →
      ((configTree N).rel .L [a'] ↔ β = false) :=
    fun β a a' => Lax238815Proofs.Tree.step8 N β a a'
  -- hence a witness of the third conjunct agrees with the first cell of the child
  have hchild : ∀ β a a' b, Lax238815Proofs.Tree.IsChild β a a' →
      Lax238815Proofs.Tree.Agrees N 𝔅 a b →
      ∃ b', 𝔅.rel .desc [b, b'] ∧ Lax238815Proofs.Tree.Agrees N 𝔅 a' b' :=
    fun β a a' b hc hab => (hwit β a a' b hc hab).imp fun _ hb' =>
      ⟨hb'.1, hb'.2.1, hb'.2.2.1, (hL β a a' hc).trans hb'.2.2.2.symm⟩
  -- the map `h` defined in this way, with its invariant
  obtain ⟨h, hinv, hhnext, hhchild⟩ := hdef hroot hnext hchild
  -- paper: "As the `Dᵢ` and `Cᵢ` encode depths and positions exactly, the invariant means
  -- that `h` preserves and reflects all unary predicates."
  have hunary : ∀ P : Name Empty, IsEncUnary N P →
      ∀ a, (configTree N).rel P [a] ↔ 𝔅.rel P [h a] :=
    fun P hP a => Lax238815Proofs.Tree.step9 N 𝔅 a (h a) (hinv a) P hP
  -- paper: "Finally, `↓⁺^𝔄` is the transitive closure of the pairs of a cell and its next
  -- cell, and of all `(w·1^N, wb·0^N)`."
  have hclosure : ∀ a b : Cell N, (configTree N).rel .desc [a, b] ↔
      Relation.TransGen Lax238815Proofs.Tree.Link a b :=
    Lax238815Proofs.Tree.step10 N
  -- paper: "As `h` maps them into the transitive relation `↓⁺^𝔅`, it preserves `↓⁺`."
  have hmaps : ∀ a b, Lax238815Proofs.Tree.Link a b → 𝔅.rel .desc [h a, h b] :=
    fun a b hab => hab.elim (hhnext a b) fun hc => hc.elim fun β hβ => hhchild β a b hβ
  -- so `h` maps their transitive closure into `↓⁺^𝔅`
  have hgen : ∀ a b, Relation.TransGen Lax238815Proofs.Tree.Link a b →
      𝔅.rel .desc [h a, h b] := by
    intro a b hab
    induction hab with
    | single hl => exact hmaps _ _ hl
    | tail _ hl ih => exact hT _ _ _ ih (hmaps _ _ hl)
  have hdesc : ∀ a b, (configTree N).rel .desc [a, b] → 𝔅.rel .desc [h a, h b] :=
    fun a b hab => hgen a b ((hclosure a b).mp hab)
  exact ⟨h, hunary, hdesc⟩

end Lax238815Proofs
