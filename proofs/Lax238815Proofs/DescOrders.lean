import Mathlib.Tactic
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Relation
import Lax238815.DescOrders
import Lax238815Proofs.ConfigTreeFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Descendants by two linear orders

The formula `x ≺₁ y ∧ y ≺₂ x` defines a transitive relation in every structure with two
linear orders, and the descendant relation `↓⁺` of the `N`-configuration tree is defined by
it for two suitable linear orders of the cells. The paper's proof: the formula defines the
intersection of `≺₁` with the converse of `≺₂`, which is transitive. For the second part,
`↓⁺` is the proper-ancestor relation of a rooted tree on the cells, and the two orders are
the pre-order and the post-order traversals of this tree: a proper ancestor of a cell comes
before it in pre-order and after it in post-order, while the two traversals order
incomparable cells alike.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ConfigurationTree

/-- Paper: "The formula defines the intersection of $\prec_1$ with the converse of
$\prec_2$,"
Paper uses: none -/
theorem DescOrders.step1 {ν κ A : Type} (𝔄 : Struct ν κ A) (a b : A) :
    𝔄.Sat (asg a b) (Lax238815.DescOrders.descBy Term.x Term.y) ↔
      strict (𝔄.ord (.le 1)) a b ∧ strict (𝔄.ord (.le 2)) b a := by
  exact Iff.rfl

/-- Paper: "which is transitive."
Paper uses: none -/
theorem DescOrders.step2 {A : Type} (le₁ le₂ : A → A → Prop) (h₁ : IsLinOrd le₁)
    (h₂ : IsLinOrd le₂) (a b c : A) :
    strict le₁ a b ∧ strict le₂ b a → strict le₁ b c ∧ strict le₂ c b →
      strict le₁ a c ∧ strict le₂ c a := by
  rintro ⟨⟨hab, _⟩, ⟨hba', hnab'⟩⟩ ⟨⟨hbc, hncb⟩, ⟨hcb', _⟩⟩
  exact ⟨⟨h₁.trans a b c hab hbc, fun hca => hncb (h₁.trans c a b hca hab)⟩,
    ⟨h₂.trans c b a hcb' hba', fun hac => hnab' (h₂.trans a c b hac hcb')⟩⟩

/--
---
conclusion: Lax238815.DescOrders.desc_transitive
---
The formula defines the intersection of the strict order `≺₁` with the converse of the strict
order `≺₂`, and this intersection is transitive.
-/
theorem DescOrders.desc_transitive {ν κ A : Type} [Finite A] [Nonempty A]
    (𝔄 : Struct ν κ A) :
    IsLinOrd (𝔄.ord (.le 1)) → IsLinOrd (𝔄.ord (.le 2)) →
    ∀ a b c : A,
      𝔄.Sat (asg a b) (Lax238815.DescOrders.descBy Term.x Term.y) →
      𝔄.Sat (asg b c) (Lax238815.DescOrders.descBy Term.x Term.y) →
        𝔄.Sat (asg a c) (Lax238815.DescOrders.descBy Term.x Term.y) := by
  intro h₁ h₂ a b c hab hbc
  -- paper: "The formula defines the intersection of ≺₁ with the converse of ≺₂,"
  have hdef : ∀ a b : A, 𝔄.Sat (asg a b) (Lax238815.DescOrders.descBy Term.x Term.y) ↔
      strict (𝔄.ord (.le 1)) a b ∧ strict (𝔄.ord (.le 2)) b a :=
    Lax238815Proofs.DescOrders.step1 𝔄
  -- paper: "which is transitive."
  have htrans : ∀ a b c : A,
      strict (𝔄.ord (.le 1)) a b ∧ strict (𝔄.ord (.le 2)) b a →
      strict (𝔄.ord (.le 1)) b c ∧ strict (𝔄.ord (.le 2)) c b →
        strict (𝔄.ord (.le 1)) a c ∧ strict (𝔄.ord (.le 2)) c a :=
    Lax238815Proofs.DescOrders.step2 (𝔄.ord (.le 1)) (𝔄.ord (.le 2)) h₁ h₂
  exact (hdef a c).2 (htrans a b c ((hdef a b).1 hab) ((hdef b c).1 hbc))

/-- The rooted tree on the cells of the `N`-configuration tree, given by its child relation:
`b` is a child of `a` if `b` is the next cell after `a` in the configuration of `a`, or `a`
is the last cell `w·1^N` of its configuration and `b` is the first cell `w0·0^N` or `w1·0^N`
of a child configuration. The root `0^N`, the first cell of the root configuration, is the
only cell that is no child. -/
def DescOrders.child (N : ℕ) (a b : Cell N) : Prop :=
  (b.w = a.w ∧ b.position = a.position + 1) ∨
    (a.position = 2 ^ N - 1 ∧ b.position = 0 ∧ (b.w = a.w ++ [false] ∨ b.w = a.w ++ [true]))

/-- `a` is a proper ancestor of `b` in the rooted tree: `b` is reached from `a` by one or
more steps to a child. -/
def DescOrders.properAncestor (N : ℕ) (a b : Cell N) : Prop :=
  Relation.TransGen (DescOrders.child N) a b

/-- `b` lies in the subtree of `a`: `b` is reached from `a` by zero or more steps to a
child. -/
def DescOrders.inSubtree (N : ℕ) (a b : Cell N) : Prop :=
  Relation.ReflTransGen (DescOrders.child N) a b

/-- A child of a cell is a descendant of it. -/
theorem DescOrders.desc_of_child (N : ℕ) (a b : Cell N) (h : DescOrders.child N a b) :
    (configTree N).rel .desc [a, b] := by
  rw [ConfigTreeFacts.desc_iff]
  rcases h with ⟨hw, hp⟩ | ⟨_, _, hw | hw⟩
  · exact Or.inr ⟨hw.symm, by omega⟩
  · refine Or.inl ⟨⟨[false], hw.symm⟩, fun e => ?_⟩
    have := congrArg List.length hw
    rw [e] at this
    simp at this
  · refine Or.inl ⟨⟨[true], hw.symm⟩, fun e => ?_⟩
    have := congrArg List.length hw
    rw [e] at this
    simp at this

/-- Within a configuration, a cell of a larger position lies in the subtree of a cell of a
smaller one. -/
theorem DescOrders.inSubtree_of_position (N : ℕ) : ∀ (d : ℕ) (a b : Cell N), a.w = b.w →
    a.position + d = b.position → DescOrders.inSubtree N a b := by
  intro d
  induction d with
  | zero =>
    intro a b hw hp
    rw [ConfigTreeFacts.cell_ext a b hw (by omega)]
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro a b hw hp
    have hb := ConfigTreeFacts.position_lt b
    obtain ⟨l, hl, hv⟩ := ConfigTreeFacts.exists_word N (a.position + 1) (by omega)
    have hc : DescOrders.child N a ⟨a.w, l, a.hw, hl⟩ := Or.inl ⟨rfl, hv⟩
    refine Relation.ReflTransGen.head hc (ih ⟨a.w, l, a.hw, hl⟩ b hw ?_)
    show binValue l + d = b.position
    omega

/-- A cell is a proper ancestor of the cells of the configurations below its own. -/
theorem DescOrders.properAncestor_of_prefix (N : ℕ) : ∀ (s : List Bool) (x : Bool)
    (a b : Cell N), b.w = a.w ++ x :: s → DescOrders.properAncestor N a b := by
  intro s
  induction s with
  | nil =>
    intro x a b hb
    have hN : 0 < 2 ^ N := Nat.two_pow_pos N
    have ha := ConfigTreeFacts.position_lt a
    obtain ⟨l1, hl1, hv1⟩ := ConfigTreeFacts.exists_word N (2 ^ N - 1) (by omega)
    obtain ⟨l0, hl0, hv0⟩ := ConfigTreeFacts.exists_word N 0 hN
    have hpq : DescOrders.child N ⟨a.w, l1, a.hw, hl1⟩ ⟨b.w, l0, b.hw, hl0⟩ :=
      Or.inr ⟨hv1, hv0, by cases x <;> simp [hb]⟩
    have hap : DescOrders.inSubtree N a ⟨a.w, l1, a.hw, hl1⟩ :=
      DescOrders.inSubtree_of_position N (2 ^ N - 1 - a.position) a _ rfl
        (by show _ = binValue l1; omega)
    have hqb : DescOrders.inSubtree N ⟨b.w, l0, b.hw, hl0⟩ b :=
      DescOrders.inSubtree_of_position N b.position _ b rfl
        (by show binValue l0 + _ = _; omega)
    exact Relation.TransGen.trans_right hap (Relation.TransGen.head' hpq hqb)
  | cons y s ih =>
    intro x a b hb
    have hN : 0 < 2 ^ N := Nat.two_pow_pos N
    have ha := ConfigTreeFacts.position_lt a
    have hlen : (a.w ++ [x]).length < 2 ^ N := by
      have := b.hw
      rw [hb] at this
      simp at this ⊢
      omega
    obtain ⟨l1, hl1, hv1⟩ := ConfigTreeFacts.exists_word N (2 ^ N - 1) (by omega)
    obtain ⟨l0, hl0, hv0⟩ := ConfigTreeFacts.exists_word N 0 hN
    have hpq : DescOrders.child N ⟨a.w, l1, a.hw, hl1⟩ ⟨a.w ++ [x], l0, hlen, hl0⟩ :=
      Or.inr ⟨hv1, hv0, by cases x <;> simp⟩
    have hap : DescOrders.inSubtree N a ⟨a.w, l1, a.hw, hl1⟩ :=
      DescOrders.inSubtree_of_position N (2 ^ N - 1 - a.position) a _ rfl
        (by show _ = binValue l1; omega)
    have hqb : DescOrders.properAncestor N ⟨a.w ++ [x], l0, hlen, hl0⟩ b :=
      ih y ⟨a.w ++ [x], l0, hlen, hl0⟩ b (by simp [hb])
    exact Relation.TransGen.trans_right hap (Relation.TransGen.head hpq hqb)

/-- Paper: "For the second part, observe that $\downarrow^{+\mathfrak{A}}$ is the
proper-ancestor relation of the rooted tree on $A$ in which the root is $0^{\mathrm{N}}$, the
only child of a cell other than the last of its configuration is its next cell, and the
children of the last cell $w \cdot 1^{\mathrm{N}}$, for $|w| < 2^{\mathrm{N}} - 1$, are
$w0 \cdot 0^{\mathrm{N}}$ and $w1 \cdot 0^{\mathrm{N}}$."
The root is not part of the statement, which names the child relation only.
Paper uses: none -/
theorem DescOrders.step3 (N : ℕ) (a b : Cell N) :
    (configTree N).rel .desc [a, b] ↔ DescOrders.properAncestor N a b := by
  constructor
  · intro h
    rw [ConfigTreeFacts.desc_iff] at h
    rcases h with ⟨⟨t, ht⟩, hne⟩ | ⟨he, hl⟩
    · cases t with
      | nil => exact absurd (by simpa using ht) hne
      | cons x s => exact DescOrders.properAncestor_of_prefix N s x a b ht.symm
    · rcases Relation.reflTransGen_iff_eq_or_transGen.1
        (DescOrders.inSubtree_of_position N (b.position - a.position) a b he (by omega))
        with e | h
      · rw [e] at hl
        exact absurd hl (lt_irrefl _)
      · exact h
  · intro h
    induction h with
    | single h => exact DescOrders.desc_of_child N _ _ h
    | tail _ h ih => exact ConfigTreeFacts.desc_trans ih (DescOrders.desc_of_child N _ _ h)

/-- `a` and `b` lie in the subtrees of distinct children of a common ancestor `c`, which is
then their lowest common ancestor, and the child above `a` is the one that the traversals
visit first: `c` is a cell `w·1^N`, `a` lies in the subtree of `w0·0^N` and `b` in the
subtree of `w1·0^N`. -/
def DescOrders.leftOf (N : ℕ) (a b : Cell N) : Prop :=
  ∃ c a' b' : Cell N, DescOrders.child N c a' ∧ DescOrders.child N c b' ∧
    a'.w = c.w ++ [false] ∧ b'.w = c.w ++ [true] ∧
    DescOrders.inSubtree N a' a ∧ DescOrders.inSubtree N b' b

/-- The pre-order traversal of the rooted tree, as an order of the cells: a cell is visited
before the cells of its subtree, and the subtrees of the children of a cell are visited one
after the other, that of `w0·0^N` before that of `w1·0^N`. Defined by the characterisation
of this traversal: `a` is visited no later than `b` if and only if `a = b`, or `a` is a
proper ancestor of `b`, or `a` lies in the subtree visited first below the lowest common
ancestor. -/
def DescOrders.preOrder (N : ℕ) (a b : Cell N) : Prop :=
  a = b ∨ DescOrders.properAncestor N a b ∨ DescOrders.leftOf N a b

/-- The post-order traversal of the rooted tree, as an order of the cells: a cell is visited
after the cells of its subtree, and the subtrees of the children of a cell are visited one
after the other, that of `w0·0^N` before that of `w1·0^N`. Defined by the characterisation
of this traversal: `a` is visited no later than `b` if and only if `a = b`, or `b` is a
proper ancestor of `a`, or `a` lies in the subtree visited first below the lowest common
ancestor. -/
def DescOrders.postOrder (N : ℕ) (a b : Cell N) : Prop :=
  a = b ∨ DescOrders.properAncestor N b a ∨ DescOrders.leftOf N a b

/-- The configuration of a cell is a prefix of the configurations of the cells of its
subtree. -/
theorem DescOrders.prefix_of_inSubtree (N : ℕ) (a b : Cell N)
    (h : DescOrders.inSubtree N a b) : a.w <+: b.w := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with e | h
  · rw [e]
  · rcases (ConfigTreeFacts.desc_iff a b).1 ((DescOrders.step3 N a b).2 h) with h | h
    · exact h.1
    · rw [h.1]

/-- The subtree of the first cell of a configuration contains the cells of this
configuration and of those below it. -/
theorem DescOrders.inSubtree_of_first (N : ℕ) (a b : Cell N) (h0 : a.position = 0)
    (hp : a.w <+: b.w) : DescOrders.inSubtree N a b := by
  obtain ⟨t, ht⟩ := hp
  cases t with
  | nil =>
    exact DescOrders.inSubtree_of_position N b.position a b (by simpa using ht) (by omega)
  | cons x s =>
    exact Relation.TransGen.to_reflTransGen
      (DescOrders.properAncestor_of_prefix N s x a b ht.symm)

/-- Two cells lie in the subtrees of the children `w0·0^N` and `w1·0^N` of a cell `w·1^N`,
in this order, exactly if their configurations branch off at `w`, towards `0` and `1`. -/
theorem DescOrders.leftOf_iff (N : ℕ) (a b : Cell N) :
    DescOrders.leftOf N a b ↔ ∃ u s t, a.w = u ++ false :: s ∧ b.w = u ++ true :: t := by
  constructor
  · rintro ⟨c, a', b', _, _, ha', hb', hsa, hsb⟩
    obtain ⟨s, hs⟩ := DescOrders.prefix_of_inSubtree N a' a hsa
    obtain ⟨t, ht⟩ := DescOrders.prefix_of_inSubtree N b' b hsb
    exact ⟨c.w, s, t, by rw [← hs, ha']; simp, by rw [← ht, hb']; simp⟩
  · rintro ⟨u, s, t, ha, hb⟩
    have hN : 0 < 2 ^ N := Nat.two_pow_pos N
    have hu : u.length < 2 ^ N := by
      have := a.hw
      rw [ha] at this
      simp at this
      omega
    have hu0 : (u ++ [false]).length < 2 ^ N := by
      have := a.hw
      rw [ha] at this
      simp at this ⊢
      omega
    have hu1 : (u ++ [true]).length < 2 ^ N := by
      have := b.hw
      rw [hb] at this
      simp at this ⊢
      omega
    obtain ⟨l1, hl1, hv1⟩ := ConfigTreeFacts.exists_word N (2 ^ N - 1) (by omega)
    obtain ⟨l0, hl0, hv0⟩ := ConfigTreeFacts.exists_word N 0 hN
    refine ⟨⟨u, l1, hu, hl1⟩, ⟨u ++ [false], l0, hu0, hl0⟩, ⟨u ++ [true], l0, hu1, hl0⟩,
      Or.inr ⟨hv1, hv0, Or.inl rfl⟩, Or.inr ⟨hv1, hv0, Or.inr rfl⟩, rfl, rfl, ?_, ?_⟩
    · exact DescOrders.inSubtree_of_first N _ a hv0 ⟨s, by simp [ha]⟩
    · exact DescOrders.inSubtree_of_first N _ b hv0 ⟨t, by simp [hb]⟩

/-- Two words are comparable by the prefix order, or they branch off after a common
prefix. -/
theorem DescOrders.prefix_or_branch : ∀ l₁ l₂ : List Bool, l₁ <+: l₂ ∨ l₂ <+: l₁ ∨
    ∃ u s t, (l₁ = u ++ false :: s ∧ l₂ = u ++ true :: t) ∨
      (l₁ = u ++ true :: s ∧ l₂ = u ++ false :: t)
  | [], _ => Or.inl List.nil_prefix
  | _ :: _, [] => Or.inr (Or.inl List.nil_prefix)
  | x :: l₁, y :: l₂ => by
    by_cases hxy : x = y
    · subst hxy
      rcases DescOrders.prefix_or_branch l₁ l₂ with h | h | ⟨u, s, t, h | h⟩
      · exact Or.inl (List.cons_prefix_cons.2 ⟨rfl, h⟩)
      · exact Or.inr (Or.inl (List.cons_prefix_cons.2 ⟨rfl, h⟩))
      · exact Or.inr (Or.inr ⟨x :: u, s, t, Or.inl ⟨by simp [h.1], by simp [h.2]⟩⟩)
      · exact Or.inr (Or.inr ⟨x :: u, s, t, Or.inr ⟨by simp [h.1], by simp [h.2]⟩⟩)
    · refine Or.inr (Or.inr ⟨[], l₁, l₂, ?_⟩)
      cases x <;> cases y <;> simp at hxy ⊢

/-- Cells whose configurations are comparable by the prefix order are equal, or one is a
proper ancestor of the other. -/
theorem DescOrders.comparable_of_prefix (N : ℕ) (a b : Cell N) (h : a.w <+: b.w) :
    a = b ∨ DescOrders.properAncestor N a b ∨ DescOrders.properAncestor N b a := by
  by_cases he : a.w = b.w
  · rcases lt_trichotomy a.position b.position with hl | hl | hl
    · exact Or.inr (Or.inl ((DescOrders.step3 N a b).1
        ((ConfigTreeFacts.desc_iff a b).2 (Or.inr ⟨he, hl⟩))))
    · exact Or.inl (ConfigTreeFacts.cell_ext a b he hl)
    · exact Or.inr (Or.inr ((DescOrders.step3 N b a).1
        ((ConfigTreeFacts.desc_iff b a).2 (Or.inr ⟨he.symm, hl⟩))))
  · exact Or.inr (Or.inl ((DescOrders.step3 N a b).1
      ((ConfigTreeFacts.desc_iff a b).2 (Or.inl ⟨h, he⟩))))

/-- Two cells are equal, or one is a proper ancestor of the other, or they lie in the
subtrees of the two children of a cell. -/
theorem DescOrders.five_cases (N : ℕ) (a b : Cell N) :
    a = b ∨ DescOrders.properAncestor N a b ∨ DescOrders.properAncestor N b a ∨
      DescOrders.leftOf N a b ∨ DescOrders.leftOf N b a := by
  rcases DescOrders.prefix_or_branch a.w b.w with h | h | ⟨u, s, t, h | h⟩
  · rcases DescOrders.comparable_of_prefix N a b h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases DescOrders.comparable_of_prefix N b a h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((DescOrders.leftOf_iff N a b).2 ⟨u, s, t, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((DescOrders.leftOf_iff N b a).2 ⟨u, t, s, h.2, h.1⟩))))

/-- A word over `{0, 1}` as a word over the numbers `1, 2`, closed by the end marker `e`. -/
def DescOrders.code (e : ℕ) (w : List Bool) : List ℕ :=
  w.map (fun b => b.toNat + 1) ++ [e]

/-- Words that first differ at a position where the first has the smaller letter are in
lexicographic order. -/
theorem DescOrders.append_cons_lt (u : List ℕ) (x y : ℕ) (s t : List ℕ) (h : x < y) :
    u ++ x :: s < u ++ y :: t := by
  induction u with
  | nil => exact List.Lex.rel h
  | cons z u ih => exact List.Lex.cons ih

/-- The code of a word with a letter singled out. -/
theorem DescOrders.code_append_cons (e : ℕ) (w : List Bool) (x : Bool) (s : List Bool) :
    DescOrders.code e (w ++ x :: s) =
      w.map (fun b => b.toNat + 1) ++ (x.toNat + 1) :: DescOrders.code e s := by
  simp [DescOrders.code]

/-- The code is injective. -/
theorem DescOrders.code_inj (e : ℕ) (w w' : List Bool)
    (h : DescOrders.code e w = DescOrders.code e w') : w = w' := by
  have h' := (List.append_left_inj [e]).1 h
  refine List.map_injective_iff.2 ?_ h'
  intro x y hxy
  cases x <;> cases y <;> simp at hxy ⊢

/-- With the smallest end marker, a proper prefix has the smaller code. -/
theorem DescOrders.code_zero_lt (w : List Bool) (x : Bool) (s : List Bool) :
    DescOrders.code 0 w < DescOrders.code 0 (w ++ x :: s) := by
  rw [DescOrders.code_append_cons]
  exact DescOrders.append_cons_lt _ 0 (x.toNat + 1) [] _ (by omega)

/-- With the largest end marker, a proper prefix has the larger code. -/
theorem DescOrders.code_three_lt (w : List Bool) (x : Bool) (s : List Bool) :
    DescOrders.code 3 (w ++ x :: s) < DescOrders.code 3 w := by
  rw [DescOrders.code_append_cons]
  exact DescOrders.append_cons_lt _ (x.toNat + 1) 3 _ [] (by cases x <;> simp)

/-- Words that branch off after a common prefix: the one that continues with `0` has the
smaller code. -/
theorem DescOrders.code_branch_lt (e : ℕ) (u s t : List Bool) :
    DescOrders.code e (u ++ false :: s) < DescOrders.code e (u ++ true :: t) := by
  rw [DescOrders.code_append_cons, DescOrders.code_append_cons]
  exact DescOrders.append_cons_lt _ _ _ _ _ (by simp)

/-- The key of a cell for the pre-order traversal: its configuration, coded with the smallest
end marker, and then its position. -/
def DescOrders.preKey {N : ℕ} (a : Cell N) : List ℕ ×ₗ ℕ :=
  toLex (DescOrders.code 0 a.w, a.position)

/-- The key of a cell for the post-order traversal: its configuration, coded with the largest
end marker, and then its position, in reverse order. -/
def DescOrders.postKey {N : ℕ} (a : Cell N) : List ℕ ×ₗ ℕᵒᵈ :=
  toLex (DescOrders.code 3 a.w, OrderDual.toDual a.position)

/-- The pre-order key is injective. -/
theorem DescOrders.preKey_injective (N : ℕ) :
    Function.Injective (DescOrders.preKey : Cell N → _) := by
  intro a b h
  have h' := Prod.ext_iff.1 (toLex.injective h)
  exact ConfigTreeFacts.cell_ext a b (DescOrders.code_inj 0 _ _ h'.1) h'.2

/-- The post-order key is injective. -/
theorem DescOrders.postKey_injective (N : ℕ) :
    Function.Injective (DescOrders.postKey : Cell N → _) := by
  intro a b h
  have h' := Prod.ext_iff.1 (toLex.injective h)
  exact ConfigTreeFacts.cell_ext a b (DescOrders.code_inj 3 _ _ h'.1) (OrderDual.toDual_inj.1 h'.2)

/-- A proper ancestor has the smaller pre-order key. -/
theorem DescOrders.preKey_lt_of_properAncestor (N : ℕ) (a b : Cell N)
    (h : DescOrders.properAncestor N a b) : DescOrders.preKey a < DescOrders.preKey b := by
  have h := (ConfigTreeFacts.desc_iff a b).1 ((DescOrders.step3 N a b).2 h)
  rw [DescOrders.preKey, DescOrders.preKey, Prod.Lex.toLex_lt_toLex]
  rcases h with ⟨⟨t, ht⟩, hne⟩ | ⟨he, hl⟩
  · cases t with
    | nil => exact absurd (by simpa using ht) hne
    | cons x s =>
      refine Or.inl ?_
      show DescOrders.code 0 a.w < DescOrders.code 0 b.w
      rw [← ht]
      exact DescOrders.code_zero_lt a.w x s
  · exact Or.inr ⟨by show DescOrders.code 0 a.w = DescOrders.code 0 b.w; rw [he], hl⟩

/-- A proper ancestor has the larger post-order key. -/
theorem DescOrders.postKey_lt_of_properAncestor (N : ℕ) (a b : Cell N)
    (h : DescOrders.properAncestor N a b) : DescOrders.postKey b < DescOrders.postKey a := by
  have h := (ConfigTreeFacts.desc_iff a b).1 ((DescOrders.step3 N a b).2 h)
  rw [DescOrders.postKey, DescOrders.postKey, Prod.Lex.toLex_lt_toLex]
  rcases h with ⟨⟨t, ht⟩, hne⟩ | ⟨he, hl⟩
  · cases t with
    | nil => exact absurd (by simpa using ht) hne
    | cons x s =>
      refine Or.inl ?_
      show DescOrders.code 3 b.w < DescOrders.code 3 a.w
      rw [← ht]
      exact DescOrders.code_three_lt a.w x s
  · exact Or.inr ⟨by show DescOrders.code 3 b.w = DescOrders.code 3 a.w; rw [he],
      OrderDual.toDual_lt_toDual.2 hl⟩

/-- Of two cells in the subtrees of the children `w0·0^N` and `w1·0^N` of a cell, the first
has the smaller pre-order key. -/
theorem DescOrders.preKey_lt_of_leftOf (N : ℕ) (a b : Cell N) (h : DescOrders.leftOf N a b) :
    DescOrders.preKey a < DescOrders.preKey b := by
  obtain ⟨u, s, t, ha, hb⟩ := (DescOrders.leftOf_iff N a b).1 h
  rw [DescOrders.preKey, DescOrders.preKey, Prod.Lex.toLex_lt_toLex]
  refine Or.inl ?_
  show DescOrders.code 0 a.w < DescOrders.code 0 b.w
  rw [ha, hb]
  exact DescOrders.code_branch_lt 0 u s t

/-- Of two cells in the subtrees of the children `w0·0^N` and `w1·0^N` of a cell, the first
has the smaller post-order key. -/
theorem DescOrders.postKey_lt_of_leftOf (N : ℕ) (a b : Cell N)
    (h : DescOrders.leftOf N a b) : DescOrders.postKey a < DescOrders.postKey b := by
  obtain ⟨u, s, t, ha, hb⟩ := (DescOrders.leftOf_iff N a b).1 h
  rw [DescOrders.postKey, DescOrders.postKey, Prod.Lex.toLex_lt_toLex]
  refine Or.inl ?_
  show DescOrders.code 3 a.w < DescOrders.code 3 b.w
  rw [ha, hb]
  exact DescOrders.code_branch_lt 3 u s t

/-- An order of the shape `a = b ∨ P a b ∨ Q a b` is the order of a key, if the key grows
along `P` and along `Q`, and any two elements are equal or related by `P` or `Q` in one of
the two directions. -/
theorem DescOrders.order_iff_key {A α : Type} [LinearOrder α] (f : A → α)
    (P Q : A → A → Prop) (hP : ∀ a b, P a b → f a < f b) (hQ : ∀ a b, Q a b → f a < f b)
    (htot : ∀ a b, a = b ∨ P a b ∨ P b a ∨ Q a b ∨ Q b a) (a b : A) :
    (a = b ∨ P a b ∨ Q a b) ↔ f a ≤ f b := by
  constructor
  · rintro (rfl | h | h)
    · exact le_rfl
    · exact (hP a b h).le
    · exact (hQ a b h).le
  · intro hle
    rcases htot a b with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (hP b a h) (not_lt.2 hle)
    · exact Or.inr (Or.inr h)
    · exact absurd (hQ b a h) (not_lt.2 hle)

/-- An order given by an injective key into a linear order is a linear order. -/
theorem DescOrders.isLinOrd_of_key {A α : Type} [LinearOrder α] (f : A → α)
    (hf : Function.Injective f) (le : A → A → Prop) (h : ∀ a b, le a b ↔ f a ≤ f b) :
    IsLinOrd le where
  refl a := (h a a).2 le_rfl
  antisymm a b hab hba := hf (le_antisymm ((h a b).1 hab) ((h b a).1 hba))
  trans a b c hab hbc := (h a c).2 (le_trans ((h a b).1 hab) ((h b c).1 hbc))
  total a b := (le_total (f a) (f b)).imp (h a b).2 (h b a).2

/-- The strict part of an order given by a key is the strict order of the keys. -/
theorem DescOrders.strict_iff_key {A α : Type} [LinearOrder α] (f : A → α)
    (le : A → A → Prop) (h : ∀ a b, le a b ↔ f a ≤ f b) (a b : A) :
    strict le a b ↔ f a < f b := by
  unfold strict
  rw [h a b, h b a, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The pre-order traversal is the order of the pre-order keys. -/
theorem DescOrders.preOrder_iff (N : ℕ) (a b : Cell N) :
    DescOrders.preOrder N a b ↔ DescOrders.preKey a ≤ DescOrders.preKey b :=
  DescOrders.order_iff_key DescOrders.preKey (DescOrders.properAncestor N)
    (DescOrders.leftOf N) (DescOrders.preKey_lt_of_properAncestor N)
    (DescOrders.preKey_lt_of_leftOf N) (DescOrders.five_cases N) a b

/-- The post-order traversal is the order of the post-order keys. -/
theorem DescOrders.postOrder_iff (N : ℕ) (a b : Cell N) :
    DescOrders.postOrder N a b ↔ DescOrders.postKey a ≤ DescOrders.postKey b :=
  DescOrders.order_iff_key DescOrders.postKey (fun a b => DescOrders.properAncestor N b a)
    (DescOrders.leftOf N) (fun a b h => DescOrders.postKey_lt_of_properAncestor N b a h)
    (DescOrders.postKey_lt_of_leftOf N)
    (fun a b => by
      rcases DescOrders.five_cases N a b with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) a b

/-- Not in the paper: the paper takes for granted that the pre-order traversal of the
rooted tree is a linear order of its cells.
Paper uses: none -/
theorem DescOrders.preOrder_isLinOrd (N : ℕ) : IsLinOrd (DescOrders.preOrder N) := by
  exact DescOrders.isLinOrd_of_key DescOrders.preKey (DescOrders.preKey_injective N) _
    (DescOrders.preOrder_iff N)

/-- Not in the paper: the paper takes for granted that the post-order traversal of the
rooted tree is a linear order of its cells.
Paper uses: none -/
theorem DescOrders.postOrder_isLinOrd (N : ℕ) : IsLinOrd (DescOrders.postOrder N) := by
  exact DescOrders.isLinOrd_of_key DescOrders.postKey (DescOrders.postKey_injective N) _
    (DescOrders.postOrder_iff N)

/-- Paper: "A proper ancestor of a cell precedes it in pre-order and follows it in
post-order."
Paper uses: none -/
theorem DescOrders.step4 (N : ℕ) (a b : Cell N) (h : DescOrders.properAncestor N a b) :
    strict (DescOrders.preOrder N) a b ∧ strict (DescOrders.postOrder N) b a := by
  exact ⟨(DescOrders.strict_iff_key DescOrders.preKey _ (DescOrders.preOrder_iff N) a b).2
      (DescOrders.preKey_lt_of_properAncestor N a b h),
    (DescOrders.strict_iff_key DescOrders.postKey _ (DescOrders.postOrder_iff N) b a).2
      (DescOrders.postKey_lt_of_properAncestor N a b h)⟩

/-- Paper: "Incomparable cells lie in the subtrees of distinct children of their lowest
common ancestor,"
Paper uses: none -/
theorem DescOrders.step5 (N : ℕ) (a b : Cell N) (hne : a ≠ b)
    (hab : ¬ DescOrders.properAncestor N a b) (hba : ¬ DescOrders.properAncestor N b a) :
    DescOrders.leftOf N a b ∨ DescOrders.leftOf N b a := by
  rcases DescOrders.five_cases N a b with h | h | h | h | h
  · exact absurd h hne
  · exact absurd h hab
  · exact absurd h hba
  · exact Or.inl h
  · exact Or.inr h

/-- Paper: "which both traversals visit one after the other,"
Paper uses: none -/
theorem DescOrders.step6 (N : ℕ) (a b : Cell N) (h : DescOrders.leftOf N a b) :
    strict (DescOrders.preOrder N) a b ∧ strict (DescOrders.postOrder N) a b := by
  exact ⟨(DescOrders.strict_iff_key DescOrders.preKey _ (DescOrders.preOrder_iff N) a b).2
      (DescOrders.preKey_lt_of_leftOf N a b h),
    (DescOrders.strict_iff_key DescOrders.postKey _ (DescOrders.postOrder_iff N) a b).2
      (DescOrders.postKey_lt_of_leftOf N a b h)⟩

/--
---
conclusion: Lax238815.DescOrders.desc_orders
---
The relation `↓⁺` is the proper-ancestor relation of a rooted tree on the cells. The two
orders are the pre-order and the post-order traversals of this tree: a proper ancestor of a
cell comes before it in pre-order and after it in post-order, and the two traversals order
incomparable cells alike.
-/
theorem DescOrders (N : ℕ) :
    ∃ le₁ le₂ : Cell N → Cell N → Prop, IsLinOrd le₁ ∧ IsLinOrd le₂ ∧
      ∀ a b : Cell N, (configTree N).rel .desc [a, b] ↔ (strict le₁ a b ∧ strict le₂ b a) := by
  -- paper: "For the second part, observe that ↓⁺ of 𝔄 is the proper-ancestor relation of the
  -- rooted tree on A in which the root is 0^N, the only child of a cell other than the last
  -- of its configuration is its next cell, and the children of the last cell w·1^N, for
  -- |w| < 2^N − 1, are w0·0^N and w1·0^N."
  have hdesc : ∀ a b : Cell N, (configTree N).rel .desc [a, b] ↔
      Lax238815Proofs.DescOrders.properAncestor N a b :=
    Lax238815Proofs.DescOrders.step3 N
  -- paper: "Let ⪯₁ and ⪯₂ be the pre-order and the post-order traversals of this tree, both
  -- visiting w0·0^N before w1·0^N."
  refine ⟨Lax238815Proofs.DescOrders.preOrder N, Lax238815Proofs.DescOrders.postOrder N,
    ?_, ?_, ?_⟩
  -- not in the paper: the traversals of a finite rooted tree are linear orders of its nodes
  · exact Lax238815Proofs.DescOrders.preOrder_isLinOrd N
  · exact Lax238815Proofs.DescOrders.postOrder_isLinOrd N
  -- paper: "A proper ancestor of a cell precedes it in pre-order and follows it in
  -- post-order."
  have hanc : ∀ a b : Cell N, Lax238815Proofs.DescOrders.properAncestor N a b →
      strict (Lax238815Proofs.DescOrders.preOrder N) a b ∧
        strict (Lax238815Proofs.DescOrders.postOrder N) b a :=
    Lax238815Proofs.DescOrders.step4 N
  -- paper: "Incomparable cells lie in the subtrees of distinct children of their lowest
  -- common ancestor,"
  have hsub : ∀ a b : Cell N, a ≠ b → ¬ Lax238815Proofs.DescOrders.properAncestor N a b →
      ¬ Lax238815Proofs.DescOrders.properAncestor N b a →
        Lax238815Proofs.DescOrders.leftOf N a b ∨ Lax238815Proofs.DescOrders.leftOf N b a :=
    Lax238815Proofs.DescOrders.step5 N
  -- paper: "which both traversals visit one after the other,"
  have hvisit : ∀ a b : Cell N, Lax238815Proofs.DescOrders.leftOf N a b →
      strict (Lax238815Proofs.DescOrders.preOrder N) a b ∧
        strict (Lax238815Proofs.DescOrders.postOrder N) a b :=
    Lax238815Proofs.DescOrders.step6 N
  -- paper: "so ⪯₁ and ⪯₂ order them alike."
  have halike : ∀ a b : Cell N, a ≠ b → ¬ Lax238815Proofs.DescOrders.properAncestor N a b →
      ¬ Lax238815Proofs.DescOrders.properAncestor N b a →
        (strict (Lax238815Proofs.DescOrders.preOrder N) a b ↔
          strict (Lax238815Proofs.DescOrders.postOrder N) a b) := by
    intro a b hne hab hba
    rcases hsub a b hne hab hba with h | h
    · exact ⟨fun _ => (hvisit a b h).2, fun _ => (hvisit a b h).1⟩
    · exact ⟨fun h₁ => absurd (hvisit b a h).1.1 h₁.2,
        fun h₂ => absurd (hvisit b a h).2.1 h₂.2⟩
  -- paper: "Hence a ≺₁ b and b ≺₂ a hold if and only if a is a proper ancestor of b,"
  have hence : ∀ a b : Cell N,
      (strict (Lax238815Proofs.DescOrders.preOrder N) a b ∧
        strict (Lax238815Proofs.DescOrders.postOrder N) b a) ↔
          Lax238815Proofs.DescOrders.properAncestor N a b := by
    intro a b
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hab
      by_cases hba : Lax238815Proofs.DescOrders.properAncestor N b a
      · exact (hanc b a hba).1.2 h₁.1
      · by_cases heq : a = b
        -- not in the paper: equal cells; no cell is strictly before itself
        · rw [heq] at h₁
          exact h₁.2 h₁.1
        · exact ((halike a b heq hab hba).1 h₁).2 h₂.1
    · exact hanc a b
  -- paper: "i.e. if and only if a ↓⁺ b holds."
  exact fun a b => (hdesc a b).trans (hence a b).symm

end Lax238815Proofs
