import Mathlib.Tactic
import Lax238815.RunsTree
import Lax238815.Normalisation
import Lax238815.PolynomialSize
import Lax238815Proofs.ConfigTreeFacts
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Accepting runs over configuration trees

The machine accepts the input `u` if and only if some expansion of the `N`-configuration tree
by the predicates of `σ_aux` satisfies `φ_{M,u}`. From left to right, the configurations of the
tree are labelled top-down by accepting configurations of the machine, or by junk, and the
expansion that encodes these labels satisfies every conjunct of the sentence. From right to
left, the conjuncts make the children of a configuration that encodes a universal (existential)
configuration encode both of its successors (one of them); the configurations of the tree
reached in this way from the root encode configurations of the machine, which are accepting by
a bottom-up induction.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree Lax238815.Machines
open Lax238815.TreeFormula Lax238815.RunFormula

/-- The label of a configuration `w` of the tree: a configuration `c_w` of the machine, or
junk together with a sequence of letters. -/
abbrev RunsTree.Label (M : ATM) : Type := M.Config ⊕ (ℤ → M.Letter)

/-- The label of the child `wb` of a configuration `w` of the tree, from the label of `w`;
`b = 0` is the left child. If `c_w` is universal, `w0` gets `t¹(c_w)` and `w1` gets `t²(c_w)`.
If `c_w` is existential, `w0` gets `t¹(c_w)` if it is accepting and `t²(c_w)` otherwise (a
choice: the paper takes some transition whose result is accepting), and `w1` is junk carrying
the letters of `c_w`. If `c_w` is halting, both children are junk carrying the letters of
`c_w`. The children of junk are junk with the same letters. -/
noncomputable def RunsTree.child {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition) :
    RunsTree.Label M → Bool → RunsTree.Label M
  | .inl c, b =>
    match M.kind c.state with
    | .universal =>
      .inl (c.apply (if b then t₂ c.state c.scanned else t₁ c.state c.scanned))
    | .existential =>
      if b then .inr c.tape
      else
        .inl (c.apply (@ite _ (M.Accepting (c.apply (t₁ c.state c.scanned)))
          (Classical.propDecidable _) (t₁ c.state c.scanned) (t₂ c.state c.scanned)))
    | _ => .inr c.tape
  | .inr τ, _ => .inr τ

/-- The top-down assignment of labels to the configurations `w` of the tree: the root gets
the initial configuration on `u`, and the children are labelled by `RunsTree.child`. -/
noncomputable def RunsTree.assign {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter) (w : List Bool) : RunsTree.Label M :=
  w.foldl (RunsTree.child t₁ t₂) (.inl (M.initial u))

/-- In the expansion of the tree by `P`, the configuration `w` encodes the configuration `c`
of the machine: the only predicates of `σ_aux` holding in cells of `w` are `A_a` in the cell
of each position `i`, where `a` is the `i`-th letter of `c`, and `H` and `Q_q` in the cell of
position `p`, where the head of `c` is on cell `p` in state `q`.

Only the letters of `c` on the cells `0, …, 2^N - 1` are constrained, so `w` may encode
several configurations; if the head of `c` is on no cell of `w`, no cell of `w` carries `H`
or a state. The paper's wording presupposes the cell of position `p`; for a configuration
reached from the initial one after `|w|` steps it exists by the normalisation passage;
`RunsTree.step16` and `RunsTree.step18` use the passage for this. -/
def RunsTree.Encodes {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (w : List Bool)
    (c : M.Config) : Prop :=
  ∀ x : Cell N, x.w = w →
    (∀ a : M.Letter, P (.A a) x ↔ a = c.tape x.position) ∧
    (P .H x ↔ (x.position : ℤ) = c.head) ∧
    ∀ q : M.State, P (.Q q) x ↔ ((x.position : ℤ) = c.head ∧ q = c.state)

/-- In the expansion of the tree by `P`, the configuration `w` is junk carrying the letters
`τ`: its cells carry their letters, but neither head nor state. -/
def RunsTree.Junk {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (w : List Bool)
    (τ : ℤ → M.Letter) : Prop :=
  ∀ x : Cell N, x.w = w →
    (∀ a : M.Letter, P (.A a) x ↔ a = τ x.position) ∧ ¬ P .H x ∧ ∀ q : M.State, ¬ P (.Q q) x

/-- There are cells `x` of `w`, `y₀` of `w0` and `y₁` of `w1` at the position of the head of
`c` with `Down(x, y₀)` and `Down(x, y₁)`, `y₀ ∈ L` and `y₁ ∉ L`. -/
def RunsTree.DownCells {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (w : List Bool)
    (c : M.Config) : Prop :=
  ∃ x y₀ y₁ : Cell N, x.w = w ∧ y₀.w = w ++ [false] ∧ y₁.w = w ++ [true] ∧
    (x.position : ℤ) = c.head ∧ (y₀.position : ℤ) = c.head ∧ (y₁.position : ℤ) = c.head ∧
    (expandBy (configTree N) P).Sat (asg x y₀) (down N Term.x Term.y) ∧
    (expandBy (configTree N) P).Sat (asg x y₁) (down N Term.x Term.y) ∧
    (expandBy (configTree N) P).Sat (asg x y₀) (unary .L Term.y) ∧
    ¬ (expandBy (configTree N) P).Sat (asg x y₁) (unary .L Term.y)

/-- The set `R` of the configurations of the tree reachable from the root by passing from
those encoding universal configurations to both children, and from those encoding existential
ones to the left child: the least set of words with these closure properties. -/
def RunsTree.R {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (w : List Bool) : Prop :=
  ∀ S : Set (List Bool), [] ∈ S →
    (∀ (v : List Bool) (c : M.Config), v ∈ S → RunsTree.Encodes P v c →
      M.kind c.state = .universal → v ++ [false] ∈ S ∧ v ++ [true] ∈ S) →
    (∀ (v : List Bool) (c : M.Config), v ∈ S → RunsTree.Encodes P v c →
      M.kind c.state = .existential → v ++ [false] ∈ S) →
    w ∈ S

/-- A structure satisfies `∀v φ` if and only if it satisfies `φ`. -/
theorem RunsTree.models_all {ν κ A : Type} (𝔅 : Struct ν κ A) (v : Var) (φ : Formula ν κ) :
    𝔅.Models (.all v φ) ↔ 𝔅.Models φ := by
  constructor
  · intro h g
    have := h g (g v)
    rwa [Function.update_eq_self] at this
  · intro h g a
    exact h _

/-- Within a configuration, the lexicographic order of the cells is that of the positions. -/
theorem RunsTree.cell_lex_iff {N : ℕ} (x y : Cell N) :
    List.Lex (· < ·) x.w' y.w' ↔ x.position < y.position :=
  ConfigTreeFacts.lex_iff x.w' y.w' (x.hw'.trans y.hw'.symm)

/-- A statement about the value of `x` under all assignments is one about all elements. -/
theorem RunsTree.forall_x {A : Type} (p : A → Prop) :
    (∀ g : Var → A, p (g .x)) ↔ ∀ x, p x :=
  ⟨fun h x => h (fun _ => x), fun h g => h (g .x)⟩

/-- A statement about the values of `x` and `y` under all assignments is one about all pairs
of elements. -/
theorem RunsTree.forall_xy {A : Type} (p : A → A → Prop) :
    (∀ g : Var → A, p (g .x) (g .y)) ↔ ∀ x y, p x y :=
  ⟨fun h x y => h (asg x y), fun h g => h (g .x) (g .y)⟩

/-- The atom `A_a(v)` in an expansion of the tree. -/
theorem RunsTree.sat_letter {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (g : Var → Cell N)
    (a : M.Letter) (v : Var) :
    (expandBy (configTree N) P).Sat g (letter a (.var v)) ↔ P (.A a) (g v) := Iff.rfl

/-- The atom `Q_q(v)` in an expansion of the tree. -/
theorem RunsTree.sat_state {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (g : Var → Cell N)
    (q : M.State) (v : Var) :
    (expandBy (configTree N) P).Sat g (state q (.var v)) ↔ P (.Q q) (g v) := Iff.rfl

/-- The atom `H(v)` in an expansion of the tree. -/
theorem RunsTree.sat_head {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (g : Var → Cell N)
    (v : Var) :
    (expandBy (configTree N) P).Sat g (head (.var v)) ↔ P .H (g v) := Iff.rfl

/-- The atom `L(v)` in an expansion of the tree. -/
theorem RunsTree.sat_L {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v : Var) :
    (expandBy (configTree N) P).Sat g (unary .L (.var v)) ↔ (g v).w.getLast? = some false :=
  Iff.rfl

/-- The atom `v ↓⁺ v'` in an expansion of the tree. -/
theorem RunsTree.sat_desc {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (desc (.var v) (.var v')) ↔
      ((g v).w <+: (g v').w ∧ (g v).w ≠ (g v').w) ∨
        ((g v).w = (g v').w ∧ List.Lex (· < ·) (g v).w' (g v').w') := Iff.rfl

/-- In an expansion of the configuration tree, the depth of a cell is the number encoded at it
by the bits `D`. -/
theorem RunsTree.encoded_depth {α : Type} {N : ℕ} (P : α → Cell N → Prop) (x : Cell N) :
    Lax238815.PolynomialSize.Encoded N Name.D (expandBy (configTree N) P) x x.depth :=
  ConfigTreeFacts.encoded_depth x

/-- In an expansion of the configuration tree, the position of a cell is the number encoded at
it by the bits `C`. -/
theorem RunsTree.encoded_position {α : Type} {N : ℕ} (P : α → Cell N → Prop) (x : Cell N) :
    Lax238815.PolynomialSize.Encoded N Name.C (expandBy (configTree N) P) x x.position :=
  ConfigTreeFacts.encoded_position x

/-- The comparison `D(v) = ℓ` in an expansion of the tree. -/
theorem RunsTree.sat_valEq_D {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v : Var) (ℓ : ℕ) (hℓ : ℓ < 2 ^ N) :
    (expandBy (configTree N) P).Sat g (valEq N Name.D ℓ (.var v)) ↔ (g v).depth = ℓ :=
  (Lax238815.PolynomialSize.comparisons_express N Name.D (Or.inl rfl) _ g (.var v) (.var v)
    _ _ (RunsTree.encoded_depth P (g v)) (RunsTree.encoded_depth P (g v))).1 ℓ hℓ

/-- The comparison `C(v) = ℓ` in an expansion of the tree. -/
theorem RunsTree.sat_valEq_C {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v : Var) (ℓ : ℕ) (hℓ : ℓ < 2 ^ N) :
    (expandBy (configTree N) P).Sat g (valEq N Name.C ℓ (.var v)) ↔ (g v).position = ℓ :=
  (Lax238815.PolynomialSize.comparisons_express N Name.C (Or.inr rfl) _ g (.var v) (.var v)
    _ _ (RunsTree.encoded_position P (g v)) (RunsTree.encoded_position P (g v))).1 ℓ hℓ

/-- The comparison `C(v) ≥ ℓ` in an expansion of the tree. -/
theorem RunsTree.sat_valGe_C {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v : Var) (ℓ : ℕ) (hℓ : ℓ < 2 ^ N) :
    (expandBy (configTree N) P).Sat g (valGe N Name.C ℓ (.var v)) ↔ ℓ ≤ (g v).position :=
  (Lax238815.PolynomialSize.comparisons_express N Name.C (Or.inr rfl) _ g (.var v) (.var v)
    _ _ (RunsTree.encoded_position P (g v)) (RunsTree.encoded_position P (g v))).2.1 rfl ℓ hℓ

/-- The comparison `D(v) = D(v')` in an expansion of the tree. -/
theorem RunsTree.sat_valSame_D {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (valSame N Name.D (.var v) (.var v')) ↔
      (g v).depth = (g v').depth :=
  (Lax238815.PolynomialSize.comparisons_express N Name.D (Or.inl rfl) _ g (.var v) (.var v')
    _ _ (RunsTree.encoded_depth P (g v)) (RunsTree.encoded_depth P (g v'))).2.2.1

/-- The comparison `C(v) = C(v')` in an expansion of the tree. -/
theorem RunsTree.sat_valSame_C {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (valSame N Name.C (.var v) (.var v')) ↔
      (g v).position = (g v').position :=
  (Lax238815.PolynomialSize.comparisons_express N Name.C (Or.inr rfl) _ g (.var v) (.var v')
    _ _ (RunsTree.encoded_position P (g v)) (RunsTree.encoded_position P (g v'))).2.2.1

/-- The comparison `D(v') = D(v) + 1` in an expansion of the tree. -/
theorem RunsTree.sat_valSucc_D {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (valSucc N Name.D (.var v) (.var v')) ↔
      (g v').depth = (g v).depth + 1 :=
  (Lax238815.PolynomialSize.comparisons_express N Name.D (Or.inl rfl) _ g (.var v) (.var v')
    _ _ (RunsTree.encoded_depth P (g v)) (RunsTree.encoded_depth P (g v'))).2.2.2

/-- The comparison `C(v') = C(v) + 1` in an expansion of the tree. -/
theorem RunsTree.sat_valSucc_C {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (valSucc N Name.C (.var v) (.var v')) ↔
      (g v').position = (g v).position + 1 :=
  (Lax238815.PolynomialSize.comparisons_express N Name.C (Or.inr rfl) _ g (.var v) (.var v')
    _ _ (RunsTree.encoded_position P (g v)) (RunsTree.encoded_position P (g v'))).2.2.2

/-- `v ↓⁺ v' ∧ D(v) = D(v')` says that `v'` lies after `v` in the same configuration. -/
theorem RunsTree.sat_same {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g
        (.and (desc (.var v) (.var v')) (valSame N Name.D (.var v) (.var v'))) ↔
      (g v).w = (g v').w ∧ (g v).position < (g v').position := by
  simp only [Struct.Sat]
  rw [RunsTree.sat_desc, RunsTree.sat_valSame_D]
  constructor
  · rintro ⟨hd, hdep⟩
    rcases hd with ⟨hpre, hne⟩ | ⟨heq, hlex⟩
    · exact absurd (hpre.eq_of_length hdep) hne
    · exact ⟨heq, (RunsTree.cell_lex_iff _ _).mp hlex⟩
  · rintro ⟨hw, hpos⟩
    exact ⟨Or.inr ⟨hw, (RunsTree.cell_lex_iff _ _).mpr hpos⟩, congrArg List.length hw⟩

/-- `Next(v, v')` says that `v'` is the next cell after `v` in its configuration. -/
theorem RunsTree.sat_next {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (next N (.var v) (.var v')) ↔
      (g v).w = (g v').w ∧ (g v').position = (g v).position + 1 := by
  have hsame := RunsTree.sat_same P g v v'
  simp only [Struct.Sat] at hsame
  simp only [next, Struct.Sat]
  rw [hsame, RunsTree.sat_valSucc_C]
  constructor
  · rintro ⟨⟨hw, _⟩, hpos⟩
    exact ⟨hw, hpos⟩
  · rintro ⟨hw, hpos⟩
    exact ⟨⟨hw, by omega⟩, hpos⟩

/-- `Down(v, v')` says that `v'` has the position of `v` and lies in a child of its
configuration. -/
theorem RunsTree.sat_down {α : Type} {N : ℕ} (P : α → Cell N → Prop) (g : Var → Cell N)
    (v v' : Var) :
    (expandBy (configTree N) P).Sat g (down N (.var v) (.var v')) ↔
      (∃ b : Bool, (g v').w = (g v).w ++ [b]) ∧ (g v').position = (g v).position := by
  simp only [down, Struct.Sat]
  rw [RunsTree.sat_desc, RunsTree.sat_valSucc_D, RunsTree.sat_valSame_C]
  constructor
  · rintro ⟨⟨hd, hdep⟩, hpos⟩
    refine ⟨?_, hpos⟩
    have hdep' : (g v').w.length = (g v).w.length + 1 := hdep
    rcases hd with ⟨⟨r, hr⟩, _⟩ | ⟨heq, _⟩
    · have hlen : r.length = 1 := by
        have := congrArg List.length hr
        rw [List.length_append] at this
        omega
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨b, hr.symm⟩
    · rw [heq] at hdep'
      omega
  · rintro ⟨⟨b, hb⟩, hpos⟩
    refine ⟨⟨Or.inl ⟨⟨[b], hb.symm⟩, fun h => ?_⟩, ?_⟩, hpos⟩
    · have := congrArg List.length hb
      rw [← h, List.length_append, List.length_singleton] at this
      omega
    · show (g v').w.length = (g v).w.length + 1
      rw [hb, List.length_append, List.length_singleton]

/-- `Φ₁` in an expansion of the tree: every cell carries exactly one letter. -/
theorem RunsTree.models_phi1 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) :
    (expandBy (configTree N) P).Models (phi1 M) ↔
      ∀ x : Cell N, ∃ a : M.Letter, P (.A a) x ∧ ∀ a' : M.Letter, a' ≠ a → ¬ P (.A a') x := by
  rw [phi1, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_x _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  simp [FormulaFacts.sat_bigOr, FormulaFacts.sat_bigAnd, Struct.Sat, Term.x, RunsTree.sat_letter]

/-- `Φ₂` in an expansion of the tree: every configuration has at most one head. -/
theorem RunsTree.models_phi2 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) :
    (expandBy (configTree N) P).Models (phi2 M N) ↔
      ∀ x y : Cell N, x.w = y.w → x.position < y.position → ¬ (P .H x ∧ P .H y) := by
  rw [phi2, RunsTree.models_all, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_xy _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [Term.x, Term.y]
  rw [RunsTree.sat_same]
  simp only [Struct.Sat, RunsTree.sat_head]
  exact and_imp

/-- `Φ₃` in an expansion of the tree: exactly the head cells carry a state, one each. -/
theorem RunsTree.models_phi3 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) :
    (expandBy (configTree N) P).Models (phi3 M) ↔
      ∀ x : Cell N, (P .H x ↔ ∃ q : M.State, P (.Q q) x) ∧
        ∀ q q' : M.State, q ≠ q' → ¬ (P (.Q q) x ∧ P (.Q q') x) := by
  rw [phi3, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_x _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  simp [FormulaFacts.sat_bigOr, FormulaFacts.sat_bigAnd, FormulaFacts.sat_iff, Struct.Sat, Term.x,
    RunsTree.sat_state, RunsTree.sat_head]
  intro _
  constructor
  · intro h q q' hne h1 h2
    exact h _ q q' hne rfl ⟨h1, h2⟩
  · rintro h φ q q' hne rfl
    exact fun hh => h q q' hne hh.1 hh.2

/-- `Φ₄` in an expansion of the tree: the first cell of the root carries the head in the
initial state. -/
theorem RunsTree.models_phi4 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) :
    (expandBy (configTree N) P).Models (phi4 M N) ↔
      ∀ x : Cell N, x.depth = 0 → x.position = 0 → P .H x ∧ P (.Q M.init) x := by
  rw [phi4, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_x _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [Term.x, Struct.Sat, RunsTree.sat_head, RunsTree.sat_state]
  rw [RunsTree.sat_valEq_D P g .x 0 (Nat.two_pow_pos N),
    RunsTree.sat_valEq_C P g .x 0 (Nat.two_pow_pos N)]
  exact and_imp

/-- `Φ₅` in an expansion of the tree: the first cells of the root carry the input. -/
theorem RunsTree.models_phi5 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop)
    (u : List M.Letter) (hu : u.length < 2 ^ N) :
    (expandBy (configTree N) P).Models (phi5 M u N) ↔
      ∀ (i : Fin u.length) (x : Cell N), x.depth = 0 → x.position = i.val →
        P (.A (u.get i)) x := by
  rw [phi5, FormulaFacts.models_bigAnd]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  rw [RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_x _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [Term.x, Struct.Sat, RunsTree.sat_letter]
  rw [RunsTree.sat_valEq_D P g .x 0 (Nat.two_pow_pos N),
    RunsTree.sat_valEq_C P g .x i.val (lt_trans i.isLt hu)]
  exact and_imp

/-- `Φ₆` in an expansion of the tree: the other cells of the root are blank. -/
theorem RunsTree.models_phi6 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop)
    (u : List M.Letter) (hu : u.length < 2 ^ N) :
    (expandBy (configTree N) P).Models (phi6 M u N) ↔
      ∀ x : Cell N, x.depth = 0 → u.length ≤ x.position → P (.A M.blank) x := by
  rw [phi6, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_x _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [Term.x, Struct.Sat, RunsTree.sat_letter]
  rw [RunsTree.sat_valEq_D P g .x 0 (Nat.two_pow_pos N), RunsTree.sat_valGe_C P g .x _ hu]
  exact and_imp

/-- `Φ₇` in an expansion of the tree: cells not under the head keep their letters in the
child configurations. -/
theorem RunsTree.models_phi7 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) :
    (expandBy (configTree N) P).Models (phi7 M N) ↔
      ∀ x y : Cell N, (∃ b : Bool, y.w = x.w ++ [b]) → y.position = x.position → ¬ P .H x →
        ∀ a : M.Letter, (P (.A a) x ↔ P (.A a) y) := by
  rw [phi7, RunsTree.models_all, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_xy _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [Term.x, Term.y, Struct.Sat, RunsTree.sat_head]
  rw [RunsTree.sat_down]
  simp [FormulaFacts.sat_bigAnd, FormulaFacts.sat_iff, RunsTree.sat_letter]

/-- `Φ₈` in an expansion of the tree: no cell carries the rejecting state. -/
theorem RunsTree.models_phi8 {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (rej : M.State) :
    (expandBy (configTree N) P).Models (phi8 M rej) ↔ ∀ x : Cell N, ¬ P (.Q rej) x := by
  rw [phi8, RunsTree.models_all]
  refine Iff.trans ?_ (RunsTree.forall_x _)
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  simp only [Term.x, Struct.Sat, RunsTree.sat_state]

/-- `ψ_t(y)` for a transition `t` that moves the head to the right. -/
theorem RunsTree.sat_psi_right {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop)
    (g : Var → Cell N) (q' : M.State) (a' : M.Letter) :
    (expandBy (configTree N) P).Sat g (psi N (q', a', Dir.right)) ↔
      P (.A a') (g .y) ∧ (g .y).position ≠ 2 ^ N - 1 ∧
        ∀ x : Cell N, x.w = (g .y).w → x.position = (g .y).position + 1 →
          P .H x ∧ P (.Q q') x := by
  simp only [psi, Struct.Sat, Term.x, Term.y, FormulaFacts.sat_imp, RunsTree.sat_next,
    RunsTree.sat_letter, RunsTree.sat_head, RunsTree.sat_state]
  rw [RunsTree.sat_valEq_C P g .y _ (Nat.sub_one_lt (Nat.two_pow_pos N).ne')]
  simp [Function.update, and_assoc, eq_comm]

/-- `ψ_t(y)` for a transition `t` that moves the head to the left. -/
theorem RunsTree.sat_psi_left {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop)
    (g : Var → Cell N) (q' : M.State) (a' : M.Letter) :
    (expandBy (configTree N) P).Sat g (psi N (q', a', Dir.left)) ↔
      P (.A a') (g .y) ∧ (g .y).position ≠ 0 ∧
        ∀ x : Cell N, x.w = (g .y).w → (g .y).position = x.position + 1 →
          P .H x ∧ P (.Q q') x := by
  simp only [psi, Struct.Sat, Term.x, Term.y, FormulaFacts.sat_imp, RunsTree.sat_next,
    RunsTree.sat_letter, RunsTree.sat_head, RunsTree.sat_state]
  rw [RunsTree.sat_valEq_C P g .y _ (Nat.two_pow_pos N)]
  simp [Function.update, and_assoc]

/-- `Φ^∃_{q,a}` in an expansion of the tree, unfolded up to `Down` and `ψ`. -/
theorem RunsTree.models_phiEx {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (q : M.State)
    (a : M.Letter) (ta tb : M.Transition) :
    (expandBy (configTree N) P).Models (phiEx N q a ta tb) ↔
      ∀ g : Var → Cell N, P (.A a) (g .x) → P (.Q q) (g .x) → P .H (g .x) →
        (expandBy (configTree N) P).Sat g (down N Term.x Term.y) →
        (g .y).w.getLast? = some false →
        (expandBy (configTree N) P).Sat g (psi N ta) ∨
          (expandBy (configTree N) P).Sat g (psi N tb) := by
  rw [phiEx, RunsTree.models_all, RunsTree.models_all]
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [scans, Struct.Sat]
  constructor
  · intro h h1 h2 h3 h4 h5
    exact h ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · rintro h ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact h h1 h2 h3 h4 h5

/-- `Φ^∀_{q,a}` in an expansion of the tree, unfolded up to `Down` and `ψ`. -/
theorem RunsTree.models_phiAll {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop) (q : M.State)
    (a : M.Letter) (ta tb : M.Transition) :
    (expandBy (configTree N) P).Models (phiAll N q a ta tb) ↔
      ∀ g : Var → Cell N, P (.A a) (g .x) → P (.Q q) (g .x) → P .H (g .x) →
        (expandBy (configTree N) P).Sat g (down N Term.x Term.y) →
        ((g .y).w.getLast? = some false → (expandBy (configTree N) P).Sat g (psi N ta)) ∧
          (¬ (g .y).w.getLast? = some false →
            (expandBy (configTree N) P).Sat g (psi N tb)) := by
  rw [phiAll, RunsTree.models_all, RunsTree.models_all]
  simp only [Struct.Models]
  refine forall_congr' fun g => ?_
  rw [FormulaFacts.sat_imp]
  simp only [scans, Struct.Sat, FormulaFacts.sat_imp]
  constructor
  · intro h h1 h2 h3 h4
    exact h ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro h ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact h h1 h2 h3 h4

/-- Looking up a list inside its range. -/
theorem RunsTree.getD_lt {α : Type} (u : List α) (p : ℕ) (d : α) (h : p < u.length) :
    u.getD p d = u.get ⟨p, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- Looking up a list outside its range. -/
theorem RunsTree.getD_ge {α : Type} (u : List α) (p : ℕ) (d : α) (h : u.length ≤ p) :
    u.getD p d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- Not in the paper: the sentence `φ_{M,u}` is a conjunction, and a structure satisfies it
if and only if it satisfies each of its conjuncts.
Paper uses: none -/
theorem RunsTree.models_phiRun (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (u : List M.Letter) (N : ℕ) {A : Type}
    (𝔅 : Struct (Name (Aux M)) Empty A) :
    𝔅.Models (phiRun M t₁ t₂ rej u N) ↔
      (𝔅.Models (phi1 M) ∧ 𝔅.Models (phi2 M N) ∧ 𝔅.Models (phi3 M) ∧ 𝔅.Models (phi4 M N) ∧
        𝔅.Models (phi5 M u N) ∧ 𝔅.Models (phi6 M u N) ∧ 𝔅.Models (phi7 M N) ∧
        𝔅.Models (phi8 M rej)) ∧
      (∀ (q : M.State) (a : M.Letter), M.kind q = .existential →
        𝔅.Models (phiEx N q a (t₁ q a) (t₂ q a))) ∧
      (∀ (q : M.State) (a : M.Letter), M.kind q = .universal →
        𝔅.Models (phiAll N q a (t₁ q a) (t₂ q a))) := by
  rw [phiRun, FormulaFacts.models_and, FormulaFacts.models_and, FormulaFacts.models_bigAnd,
    FormulaFacts.models_bigAnd, FormulaFacts.models_bigAnd, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, statesOf,
      List.mem_filter, forall_exists_index, and_imp]
    constructor
    · intro h q a hq
      exact h _ q (by rw [hq]) a rfl
    · rintro h φ q hq a rfl
      refine h q a ?_
      revert hq
      cases M.kind q <;> simp
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, statesOf,
      List.mem_filter, forall_exists_index, and_imp]
    constructor
    · intro h q a hq
      exact h _ q (by rw [hq]) a rfl
    · rintro h φ q hq a rfl
      refine h q a ?_
      revert hq
      cases M.kind q <;> simp

/-- Not in the paper: the paper's states are existential, universal, accepting or rejecting,
so a non-halting state is universal or existential.
Paper uses: none -/
theorem RunsTree.kind_of_not_halting (M : ATM) (q : M.State) (hq : ¬ M.Halting q) :
    M.kind q = .universal ∨ M.kind q = .existential := by
  unfold ATM.Halting at hq
  cases h : M.kind q
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact absurd (Or.inl h) hq
  · exact absurd (Or.inr h) hq

/-- A number in `[0, 2 ^ N)` is a natural number below `2 ^ N`. -/
theorem RunsTree.head_range {N : ℕ} (h : ℤ) (h0 : 0 ≤ h) (h1 : h < 2 ^ N) :
    ∃ p : ℕ, (p : ℤ) = h ∧ p < 2 ^ N := by
  refine ⟨h.toNat, Int.toNat_of_nonneg h0, ?_⟩
  have : (h.toNat : ℤ) < ((2 ^ N : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h0]
    push_cast
    exact h1
  exact_mod_cast this

/-- A universal state is not halting. -/
theorem RunsTree.not_halting_of_universal (M : ATM) (q : M.State)
    (h : M.kind q = .universal) : ¬ M.Halting q := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

/-- An existential state is not halting. -/
theorem RunsTree.not_halting_of_existential (M : ATM) (q : M.State)
    (h : M.kind q = .existential) : ¬ M.Halting q := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

/-- In a normalised machine, `t¹(c)` and `t²(c)` are successors of a non-halting `c`. -/
theorem RunsTree.step_both (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (hM : M.Normal t₁ t₂ rej) (c : M.Config) (hc : ¬ M.Halting c.state) :
    M.Step c (c.apply (t₁ c.state c.scanned)) ∧ M.Step c (c.apply (t₂ c.state c.scanned)) := by
  have h := (hM.two c.state c.scanned hc).1
  exact ⟨⟨hc, _, by rw [h]; simp, rfl⟩, ⟨hc, _, by rw [h]; simp, rfl⟩⟩

/-- The label of a child is computed from the label of its parent. -/
theorem RunsTree.assign_snoc {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter) (w : List Bool) (b : Bool) :
    RunsTree.assign t₁ t₂ u (w ++ [b]) =
      RunsTree.child t₁ t₂ (RunsTree.assign t₁ t₂ u w) b := by
  simp [RunsTree.assign, List.foldl_append]

/-- The children of a universal configuration. -/
theorem RunsTree.child_universal {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition)
    (c : M.Config) (h : M.kind c.state = .universal) (b : Bool) :
    RunsTree.child t₁ t₂ (Sum.inl c) b =
      Sum.inl (c.apply (if b then t₂ c.state c.scanned else t₁ c.state c.scanned)) := by
  simp only [RunsTree.child, h]

/-- The right child of an existential configuration. -/
theorem RunsTree.child_existential_true {M : ATM}
    (t₁ t₂ : M.State → M.Letter → M.Transition) (c : M.Config)
    (h : M.kind c.state = .existential) :
    RunsTree.child t₁ t₂ (Sum.inl c) true = Sum.inr c.tape := by
  simp [RunsTree.child, h]

/-- The left child of an existential configuration. -/
theorem RunsTree.child_existential_false {M : ATM}
    (t₁ t₂ : M.State → M.Letter → M.Transition) (c : M.Config)
    (h : M.kind c.state = .existential) :
    RunsTree.child t₁ t₂ (Sum.inl c) false =
      Sum.inl (c.apply (@ite _ (M.Accepting (c.apply (t₁ c.state c.scanned)))
        (Classical.propDecidable _) (t₁ c.state c.scanned) (t₂ c.state c.scanned))) := by
  simp [RunsTree.child, h]

/-- The children of a halting configuration. -/
theorem RunsTree.child_halting {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition)
    (c : M.Config) (h : M.Halting c.state) (b : Bool) :
    RunsTree.child t₁ t₂ (Sum.inl c) b = Sum.inr c.tape := by
  rcases h with h | h <;> simp only [RunsTree.child, h]

/-- A child of `c_w` gets a configuration `t(c_w)`, or is junk with the letters of `c_w`. -/
theorem RunsTree.child_cases {M : ATM} (t₁ t₂ : M.State → M.Letter → M.Transition)
    (c : M.Config) (b : Bool) :
    (∃ t : M.Transition, RunsTree.child t₁ t₂ (Sum.inl c) b = Sum.inl (c.apply t)) ∨
      RunsTree.child t₁ t₂ (Sum.inl c) b = Sum.inr c.tape := by
  by_cases hhalt : M.Halting c.state
  · exact Or.inr (RunsTree.child_halting t₁ t₂ c hhalt b)
  · rcases RunsTree.kind_of_not_halting M c.state hhalt with hU | hE
    · exact Or.inl ⟨_, RunsTree.child_universal t₁ t₂ c hU b⟩
    · cases b
      · exact Or.inl ⟨_, RunsTree.child_existential_false t₁ t₂ c hE⟩
      · exact Or.inr (RunsTree.child_existential_true t₁ t₂ c hE)

/-- If the child configuration encodes `t(c)`, whose head is on one of the cells of the
tree, then `ψ_t` holds in the cell of the child at the position of the head of `c`. -/
theorem RunsTree.sat_psi_of_encodes {M : ATM} {N : ℕ} (P : Aux M → Cell N → Prop)
    (v : List Bool) (c : M.Config) (t : M.Transition) (g : Var → Cell N)
    (henc : RunsTree.Encodes P v (c.apply t)) (hy : (g .y).w = v)
    (hp : ((g .y).position : ℤ) = c.head)
    (hrange : ∃ p : ℕ, (p : ℤ) = (c.apply t).head ∧ p < 2 ^ N) :
    (expandBy (configTree N) P).Sat g (psi N t) := by
  obtain ⟨p, hp', hpN⟩ := hrange
  obtain ⟨q', a', d⟩ := t
  have hA : P (.A a') (g .y) :=
    ((henc (g .y) hy).1 a').mpr (by rw [hp]; simp [ATM.Config.apply])
  cases d
  · have hhead : (c.apply (q', a', Dir.left)).head = c.head - 1 := rfl
    rw [RunsTree.sat_psi_left]
    refine ⟨hA, by omega, fun x hxw hxp => ?_⟩
    obtain ⟨-, hH, hQ⟩ := henc x (hxw.trans hy)
    have hx : (x.position : ℤ) = (c.apply (q', a', Dir.left)).head := by omega
    exact ⟨hH.mpr hx, (hQ q').mpr ⟨hx, rfl⟩⟩
  · have hhead : (c.apply (q', a', Dir.right)).head = c.head + 1 := rfl
    rw [RunsTree.sat_psi_right]
    refine ⟨hA, by omega, fun x hxw hxp => ?_⟩
    obtain ⟨-, hH, hQ⟩ := henc x (hxw.trans hy)
    have hx : (x.position : ℤ) = (c.apply (q', a', Dir.right)).head := by omega
    exact ⟨hH.mpr hx, (hQ q').mpr ⟨hx, rfl⟩⟩

/-- Paper: "Every~$c_w$ below will be reached from it after $|w|$~steps."
Paper uses: none -/
theorem RunsTree.step1 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) :
    ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      M.ReachIn w.length (M.initial u) c := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro c hc
    have hroot : RunsTree.assign t₁ t₂ u [] = Sum.inl (M.initial u) := rfl
    rw [hroot] at hc
    cases hc
    exact ATM.ReachIn.zero _
  | append_singleton w b ih =>
    intro c' hc'
    rw [RunsTree.assign_snoc] at hc'
    have hlen : (w ++ [b]).length = w.length + 1 := by simp
    rw [hlen]
    rcases hlab : RunsTree.assign t₁ t₂ u w with c | τ
    · have hreach := ih c hlab
      rw [hlab] at hc'
      by_cases hhalt : M.Halting c.state
      · rw [RunsTree.child_halting t₁ t₂ c hhalt] at hc'
        cases hc'
      · obtain ⟨hs1, hs2⟩ := RunsTree.step_both M t₁ t₂ rej hM c hhalt
        rcases RunsTree.kind_of_not_halting M c.state hhalt with hU | hE
        · rw [RunsTree.child_universal t₁ t₂ c hU] at hc'
          cases b
          · simp only [Bool.false_eq_true, if_false, Sum.inl.injEq] at hc'
            subst hc'
            exact ATM.ReachIn.succ hreach hs1
          · simp only [if_true, Sum.inl.injEq] at hc'
            subst hc'
            exact ATM.ReachIn.succ hreach hs2
        · cases b
          · rw [RunsTree.child_existential_false t₁ t₂ c hE] at hc'
            simp only [Sum.inl.injEq] at hc'
            subst hc'
            by_cases hA : M.Accepting (c.apply (t₁ c.state c.scanned))
            · rw [if_pos hA]
              exact ATM.ReachIn.succ hreach hs1
            · rw [if_neg hA]
              exact ATM.ReachIn.succ hreach hs2
          · rw [RunsTree.child_existential_true t₁ t₂ c hE] at hc'
            cases hc'
    · rw [hlab] at hc'
      cases hc'

/-- Paper: "If $q$ is universal, then $t^1_{q,a}(c_w)$ and~$t^2_{q,a}(c_w)$ are
accepting, and we assign them to $w0$ and~$w1$, respectively."
Paper uses: none -/
theorem RunsTree.step2 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (c : M.Config) (hc : M.Accepting c)
    (hq : M.kind c.state = .universal) :
    M.Accepting (c.apply (t₁ c.state c.scanned)) ∧
      M.Accepting (c.apply (t₂ c.state c.scanned)) := by
  have hnh := RunsTree.not_halting_of_universal M c.state hq
  obtain ⟨hs1, hs2⟩ := RunsTree.step_both M t₁ t₂ rej hM c hnh
  cases hc with
  | accepting _ h =>
    rw [hq] at h
    cases h
  | existential _ c' h _ _ =>
    rw [hq] at h
    cases h
  | universal _ _ hall => exact ⟨hall _ hs1, hall _ hs2⟩

/-- Paper: "If $q$ is existential, then $t(c_w)$ is accepting for some
$t \in \set{t^1_{q,a}, t^2_{q,a}}$; we assign it to~$w0$, and declare $w1$
and all configurations below it junk, carrying the letters of~$c_w$."
Paper uses: none -/
theorem RunsTree.step3 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (c : M.Config) (hc : M.Accepting c)
    (hq : M.kind c.state = .existential) :
    ∃ t : M.Transition, (t = t₁ c.state c.scanned ∨ t = t₂ c.state c.scanned) ∧
      M.Accepting (c.apply t) := by
  cases hc with
  | accepting _ h =>
    rw [hq] at h
    cases h
  | existential _ c' _ hstep hacc =>
    obtain ⟨hnh, t, ht, rfl⟩ := hstep
    rw [(hM.two c.state c.scanned hnh).1] at ht
    exact ⟨t, by simpa using ht, hacc⟩
  | universal _ h _ =>
    rw [hq] at h
    cases h

/-- Every `c_w` of the top-down assignment is accepting: the root because the initial
configuration is accepting, the children by the universal and the existential case.

Paper: "Top-down, we assign to each configuration~$w$ of~$\strA$ either an accepting
configuration~$c_w$ of~$\autM$, or the label \emph{junk} together with a
sequence of letters." (the claim that every `c_w` is accepting)
Paper uses: none -/
theorem RunsTree.step4 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter)
    (hroot : RunsTree.assign t₁ t₂ u [] = Sum.inl (M.initial u))
    (hinit : M.Accepting (M.initial u))
    (huniv : ∀ c : M.Config, M.Accepting c → M.kind c.state = .universal →
      M.Accepting (c.apply (t₁ c.state c.scanned)) ∧
        M.Accepting (c.apply (t₂ c.state c.scanned)))
    (hexi : ∀ c : M.Config, M.Accepting c → M.kind c.state = .existential →
      ∃ t : M.Transition, (t = t₁ c.state c.scanned ∨ t = t₂ c.state c.scanned) ∧
        M.Accepting (c.apply t)) :
    ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      M.Accepting c := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro c hc
    rw [hroot] at hc
    cases hc
    exact hinit
  | append_singleton w b ih =>
    intro c' hc'
    rw [RunsTree.assign_snoc] at hc'
    rcases hlab : RunsTree.assign t₁ t₂ u w with c | τ
    · have hacc := ih c hlab
      rw [hlab] at hc'
      by_cases hhalt : M.Halting c.state
      · rw [RunsTree.child_halting t₁ t₂ c hhalt] at hc'
        cases hc'
      · rcases RunsTree.kind_of_not_halting M c.state hhalt with hU | hE
        · rw [RunsTree.child_universal t₁ t₂ c hU] at hc'
          obtain ⟨ha1, ha2⟩ := huniv c hacc hU
          cases b
          · simp only [Bool.false_eq_true, if_false, Sum.inl.injEq] at hc'
            subst hc'
            exact ha1
          · simp only [if_true, Sum.inl.injEq] at hc'
            subst hc'
            exact ha2
        · cases b
          · rw [RunsTree.child_existential_false t₁ t₂ c hE] at hc'
            simp only [Sum.inl.injEq] at hc'
            subst hc'
            by_cases hA : M.Accepting (c.apply (t₁ c.state c.scanned))
            · rw [if_pos hA]
              exact hA
            · rw [if_neg hA]
              obtain ⟨t, ht, hacct⟩ := hexi c hacc hE
              rcases ht with rfl | rfl
              · exact absurd hacct hA
              · exact hacct
          · rw [RunsTree.child_existential_true t₁ t₂ c hE] at hc'
            cases hc'
    · rw [hlab] at hc'
      cases hc'

/-- Paper: "We expand~$\strA$ so that every~$w$ encodes its~$c_w$, while junk
configurations carry their letters, but neither head nor~state."
Paper uses: none -/
theorem RunsTree.step5 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter) (N : ℕ) :
    ∃ P : Aux M → Cell N → Prop,
      (∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
        RunsTree.Encodes P w c) ∧
      (∀ (w : List Bool) (τ : ℤ → M.Letter), RunsTree.assign t₁ t₂ u w = Sum.inr τ →
        RunsTree.Junk P w τ) := by
  refine ⟨fun p x =>
    match p with
    | .A a =>
      (∀ c : M.Config, RunsTree.assign t₁ t₂ u x.w = Sum.inl c → a = c.tape x.position) ∧
        ∀ τ : ℤ → M.Letter, RunsTree.assign t₁ t₂ u x.w = Sum.inr τ → a = τ x.position
    | .H => ∃ c : M.Config, RunsTree.assign t₁ t₂ u x.w = Sum.inl c ∧
        (x.position : ℤ) = c.head
    | .Q q => ∃ c : M.Config, RunsTree.assign t₁ t₂ u x.w = Sum.inl c ∧
        (x.position : ℤ) = c.head ∧ q = c.state, ?_, ?_⟩
  · intro w c hw x hx
    subst hx
    refine ⟨fun a => ?_, ?_, fun q => ?_⟩ <;> simp [hw]
  · intro w τ hw x hx
    subst hx
    refine ⟨fun a => ?_, ?_, fun q => ?_⟩ <;> simp [hw]

/-- Paper: "Then $\Phi_1$--$\Phi_6$ hold by construction, and $\Phi_8$ holds as no~$c_w$
is rejecting." (the first clause)
The sentence cites nothing; that it rests on the comparisons of depths and positions
expressing what they say is a reading.
Paper uses: Lax238815.PolynomialSize.comparisons_express -/
theorem RunsTree.step6 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N) (P : Aux M → Cell N → Prop)
    (hroot : RunsTree.assign t₁ t₂ u [] = Sum.inl (M.initial u))
    (henc : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      RunsTree.Encodes P w c)
    (hjunk : ∀ (w : List Bool) (τ : ℤ → M.Letter), RunsTree.assign t₁ t₂ u w = Sum.inr τ →
      RunsTree.Junk P w τ) :
    (expandBy (configTree N) P).Models (phi1 M) ∧
      (expandBy (configTree N) P).Models (phi2 M N) ∧
      (expandBy (configTree N) P).Models (phi3 M) ∧
      (expandBy (configTree N) P).Models (phi4 M N) ∧
      (expandBy (configTree N) P).Models (phi5 M u N) ∧
      (expandBy (configTree N) P).Models (phi6 M u N) := by
  have key : ∀ x : Cell N,
      (∃ c : M.Config, RunsTree.Encodes P x.w c) ∨
        (∃ τ : ℤ → M.Letter, RunsTree.Junk P x.w τ) := by
    intro x
    rcases h : RunsTree.assign t₁ t₂ u x.w with c | τ
    · exact Or.inl ⟨c, henc _ _ h⟩
    · exact Or.inr ⟨τ, hjunk _ _ h⟩
  have hrootenc := henc [] _ hroot
  have htape : ∀ p : ℕ, (M.initial u).tape (p : ℤ) = u.getD p M.blank := by
    intro p
    simp [ATM.initial]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RunsTree.models_phi1]
    intro x
    rcases key x with ⟨c, hc⟩ | ⟨τ, hτ⟩
    · obtain ⟨hA, -, -⟩ := hc x rfl
      exact ⟨c.tape x.position, (hA _).mpr rfl, fun a' hne ha' => hne ((hA a').mp ha')⟩
    · obtain ⟨hA, -, -⟩ := hτ x rfl
      exact ⟨τ x.position, (hA _).mpr rfl, fun a' hne ha' => hne ((hA a').mp ha')⟩
  · rw [RunsTree.models_phi2]
    rintro x y hxy hlt ⟨hx, hy⟩
    rcases key x with ⟨c, hc⟩ | ⟨τ, hτ⟩
    · have e1 := (hc x rfl).2.1.mp hx
      have e2 := (hc y hxy.symm).2.1.mp hy
      omega
    · exact (hτ x rfl).2.1 hx
  · rw [RunsTree.models_phi3]
    intro x
    rcases key x with ⟨c, hc⟩ | ⟨τ, hτ⟩
    · obtain ⟨-, hH, hQ⟩ := hc x rfl
      exact ⟨⟨fun h => ⟨c.state, (hQ _).mpr ⟨hH.mp h, rfl⟩⟩,
        fun ⟨q, hq⟩ => hH.mpr ((hQ q).mp hq).1⟩,
        fun q q' hne ⟨e1, e2⟩ => hne (((hQ q).mp e1).2.trans ((hQ q').mp e2).2.symm)⟩
    · obtain ⟨-, hH, hQ⟩ := hτ x rfl
      exact ⟨⟨fun h => absurd h hH, fun ⟨q, hq⟩ => absurd hq (hQ q)⟩,
        fun q _ _ ⟨e1, _⟩ => hQ q e1⟩
  · rw [RunsTree.models_phi4]
    intro x hd hp
    obtain ⟨-, hH, hQ⟩ := hrootenc x (List.eq_nil_of_length_eq_zero hd)
    have hpos : (x.position : ℤ) = (M.initial u).head := by
      rw [hp]
      rfl
    exact ⟨hH.mpr hpos, (hQ _).mpr ⟨hpos, rfl⟩⟩
  · rw [RunsTree.models_phi5 P u hu]
    intro i x hd hp
    obtain ⟨hA, -, -⟩ := hrootenc x (List.eq_nil_of_length_eq_zero hd)
    refine (hA _).mpr ?_
    rw [hp, htape, RunsTree.getD_lt _ _ _ i.isLt]
  · rw [RunsTree.models_phi6 P u hu]
    intro x hd hp
    obtain ⟨hA, -, -⟩ := hrootenc x (List.eq_nil_of_length_eq_zero hd)
    refine (hA _).mpr ?_
    rw [htape, RunsTree.getD_ge _ _ _ hp]

/-- Paper: "Then $\Phi_1$--$\Phi_6$ hold by construction, and $\Phi_8$ holds as no~$c_w$
is rejecting." (the second clause)
Paper uses: none -/
theorem RunsTree.step7 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (P : Aux M → Cell N → Prop)
    (henc : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      RunsTree.Encodes P w c)
    (hjunk : ∀ (w : List Bool) (τ : ℤ → M.Letter), RunsTree.assign t₁ t₂ u w = Sum.inr τ →
      RunsTree.Junk P w τ)
    (hinv : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      M.Accepting c ∧ M.ReachIn w.length (M.initial u) c) :
    (expandBy (configTree N) P).Models (phi8 M rej) := by
  rw [RunsTree.models_phi8]
  intro x hx
  rcases h : RunsTree.assign t₁ t₂ u x.w with c | τ
  · have hq := ((henc _ _ h x rfl).2.2 rej).mp hx
    have hacc := (hinv _ _ h).1
    have hk : M.kind c.state = .rejecting := by
      rw [← hq.2]
      exact (hM.rej_only rej).mpr rfl
    cases hacc with
    | accepting _ h' =>
      rw [hk] at h'
      cases h'
    | existential _ _ h' _ _ =>
      rw [hk] at h'
      cases h'
    | universal _ h' _ =>
      rw [hk] at h'
      cases h'
  · exact (hjunk _ _ h x rfl).2.2 rej hx

/-- Paper: "For~$\Phi_7$, note that the letters of~$c_w$ and of the configurations assigned
to the children of~$w$ differ at most in the cell under the head of~$c_w$, and
that junk copies the letters of its parent."
The sentence cites nothing; that it rests on the comparisons of depths and positions
expressing what they say is a reading.
Paper uses: Lax238815.PolynomialSize.comparisons_express -/
theorem RunsTree.step8 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter) (N : ℕ) (P : Aux M → Cell N → Prop)
    (henc : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      RunsTree.Encodes P w c)
    (hjunk : ∀ (w : List Bool) (τ : ℤ → M.Letter), RunsTree.assign t₁ t₂ u w = Sum.inr τ →
      RunsTree.Junk P w τ) :
    (expandBy (configTree N) P).Models (phi7 M N) := by
  rw [RunsTree.models_phi7]
  rintro x y ⟨b, hy⟩ hpos hH a
  rcases h : RunsTree.assign t₁ t₂ u x.w with c | τ
  · obtain ⟨hA, hHx, -⟩ := henc _ _ h x rfl
    have hne : (x.position : ℤ) ≠ c.head := fun e => hH (hHx.mpr e)
    rcases RunsTree.child_cases t₁ t₂ c b with ⟨t, ht⟩ | ht
    · have hlab : RunsTree.assign t₁ t₂ u (x.w ++ [b]) = Sum.inl (c.apply t) := by
        rw [RunsTree.assign_snoc, h, ht]
      obtain ⟨hA', -, -⟩ := henc _ _ hlab y hy
      have htape : (c.apply t).tape (x.position : ℤ) = c.tape (x.position : ℤ) :=
        Function.update_of_ne hne _ _
      rw [hA a, hA' a, hpos, htape]
    · have hlab : RunsTree.assign t₁ t₂ u (x.w ++ [b]) = Sum.inr c.tape := by
        rw [RunsTree.assign_snoc, h, ht]
      obtain ⟨hA', -, -⟩ := hjunk _ _ hlab y hy
      rw [hA a, hA' a, hpos]
  · have hlab : RunsTree.assign t₁ t₂ u (x.w ++ [b]) = Sum.inr τ := by
      rw [RunsTree.assign_snoc, h]
      rfl
    obtain ⟨hA, -, -⟩ := hjunk _ _ h x rfl
    obtain ⟨hA', -, -⟩ := hjunk _ _ hlab y hy
    rw [hA a, hA' a, hpos]

/-- The children of `w` that are not junk get the successors of `c_w` prescribed by the
assignment. The first clause of the sentence, that heads occur only where `c_w` is defined,
is the property of junk in `RunsTree.step5`.

Paper: "Finally, heads occur only in configurations~$w$ with $c_w$ defined, and if
$c_w$ is non-halting, the non-junk children of~$w$ encode the successors
of~$c_w$ prescribed above." (the second clause)
Paper uses: none -/
theorem RunsTree.step9 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (u : List M.Letter) (w : List Bool) (c : M.Config)
    (hw : RunsTree.assign t₁ t₂ u w = Sum.inl c) :
    (M.kind c.state = .universal →
      RunsTree.assign t₁ t₂ u (w ++ [false]) = Sum.inl (c.apply (t₁ c.state c.scanned)) ∧
        RunsTree.assign t₁ t₂ u (w ++ [true]) = Sum.inl (c.apply (t₂ c.state c.scanned))) ∧
    (M.kind c.state = .existential →
      ∃ t : M.Transition, (t = t₁ c.state c.scanned ∨ t = t₂ c.state c.scanned) ∧
        RunsTree.assign t₁ t₂ u (w ++ [false]) = Sum.inl (c.apply t)) := by
  refine ⟨fun hU => ?_, fun hE => ?_⟩
  · rw [RunsTree.assign_snoc, RunsTree.assign_snoc, hw, RunsTree.child_universal t₁ t₂ c hU,
      RunsTree.child_universal t₁ t₂ c hU]
    exact ⟨rfl, rfl⟩
  · rw [RunsTree.assign_snoc, hw, RunsTree.child_existential_false t₁ t₂ c hE]
    by_cases hA : M.Accepting (c.apply (t₁ c.state c.scanned))
    · exact ⟨_, Or.inl rfl, by rw [if_pos hA]⟩
    · exact ⟨_, Or.inr rfl, by rw [if_neg hA]⟩

/-- Paper: "As the head never leaves the cells $0, \ldots, 2^{\rmN}{-}1$, the cells
receiving the heads exist, so all $\Phi^{\exists}_{q,a}$
and~$\Phi^{\forall}_{q,a}$~hold."
The sentence states that the head never leaves the cells (the normalisation passage) but
cites nothing; listing `fits`, and the comparisons for `Down`, `Next` and the guards of
`ψ_t`, is a reading.
Paper uses: Lax238815.Normalisation.fits, Lax238815.PolynomialSize.comparisons_express -/
theorem RunsTree.step10 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (P : Aux M → Cell N → Prop)
    (henc : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      RunsTree.Encodes P w c)
    (hjunk : ∀ (w : List Bool) (τ : ℤ → M.Letter), RunsTree.assign t₁ t₂ u w = Sum.inr τ →
      RunsTree.Junk P w τ)
    (hinv : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      M.Accepting c ∧ M.ReachIn w.length (M.initial u) c)
    (hchild : ∀ (w : List Bool) (c : M.Config), RunsTree.assign t₁ t₂ u w = Sum.inl c →
      (M.kind c.state = .universal →
        RunsTree.assign t₁ t₂ u (w ++ [false]) = Sum.inl (c.apply (t₁ c.state c.scanned)) ∧
          RunsTree.assign t₁ t₂ u (w ++ [true]) =
            Sum.inl (c.apply (t₂ c.state c.scanned))) ∧
      (M.kind c.state = .existential →
        ∃ t : M.Transition, (t = t₁ c.state c.scanned ∨ t = t₂ c.state c.scanned) ∧
          RunsTree.assign t₁ t₂ u (w ++ [false]) = Sum.inl (c.apply t))) :
    (∀ (q : M.State) (a : M.Letter), M.kind q = .existential →
      (expandBy (configTree N) P).Models (phiEx N q a (t₁ q a) (t₂ q a))) ∧
    (∀ (q : M.State) (a : M.Letter), M.kind q = .universal →
      (expandBy (configTree N) P).Models (phiAll N q a (t₁ q a) (t₂ q a))) := by
  have hpsi : ∀ (g : Var → Cell N) (c : M.Config) (b : Bool) (t : M.Transition),
      (g .y).w = (g .x).w ++ [b] → ((g .y).position : ℤ) = c.head →
      RunsTree.assign t₁ t₂ u ((g .x).w ++ [b]) = Sum.inl (c.apply t) →
      (expandBy (configTree N) P).Sat g (psi N t) := by
    intro g c b t hy hp hlab
    have hreach := (hinv _ _ hlab).2
    obtain ⟨-, h0, h1⟩ := Lax238815.Normalisation.fits M t₁ t₂ rej hM u N hu hN _ _ hreach
    exact RunsTree.sat_psi_of_encodes P _ c t g (henc _ _ hlab) hy hp
      (RunsTree.head_range _ h0 h1)
  have hdec : ∀ (g : Var → Cell N) (q : M.State) (a : M.Letter), P (.A a) (g .x) →
      P (.Q q) (g .x) → (expandBy (configTree N) P).Sat g (down N Term.x Term.y) →
      ∃ (c : M.Config) (b : Bool), RunsTree.assign t₁ t₂ u (g .x).w = Sum.inl c ∧
        q = c.state ∧ a = c.scanned ∧ (g .y).w = (g .x).w ++ [b] ∧
        ((g .y).position : ℤ) = c.head := by
    intro g q a hA hQ hD
    simp only [Term.x, Term.y] at hD
    rw [RunsTree.sat_down] at hD
    obtain ⟨⟨b, hb⟩, hpos⟩ := hD
    rcases h : RunsTree.assign t₁ t₂ u (g .x).w with c | τ
    · obtain ⟨hA', -, hQ'⟩ := henc _ _ h (g .x) rfl
      obtain ⟨hp, hq⟩ := (hQ' q).mp hQ
      refine ⟨c, b, rfl, hq, ?_, hb, by rw [hpos]; exact hp⟩
      rw [(hA' a).mp hA, hp]
      rfl
    · exact absurd hQ ((hjunk _ _ h (g .x) rfl).2.2 q)
  refine ⟨fun q a hq => ?_, fun q a hq => ?_⟩
  · rw [RunsTree.models_phiEx]
    intro g hA hQ _ hD hL
    obtain ⟨c, b, hlab, rfl, rfl, hy, hp⟩ := hdec g q a hA hQ hD
    have hb : b = false := by
      rw [hy] at hL
      simpa using hL
    subst hb
    obtain ⟨t, ht, hlab'⟩ := (hchild _ c hlab).2 hq
    rcases ht with rfl | rfl
    · exact Or.inl (hpsi g c false _ hy hp hlab')
    · exact Or.inr (hpsi g c false _ hy hp hlab')
  · rw [RunsTree.models_phiAll]
    intro g hA hQ _ hD
    obtain ⟨c, b, hlab, rfl, rfl, hy, hp⟩ := hdec g q a hA hQ hD
    obtain ⟨hl0, hl1⟩ := (hchild _ c hlab).1 hq
    refine ⟨fun hL => ?_, fun hL => ?_⟩
    · have hb : b = false := by
        rw [hy] at hL
        simpa using hL
      subst hb
      exact hpsi g c false _ hy hp hl0
    · have hb : b = true := by
        rw [hy] at hL
        simpa using hL
      subst hb
      exact hpsi g c true _ hy hp hl1

/-- Paper: "By~$\Phi_1$--$\Phi_6$, the root encodes the initial configuration
of~$\autM$ on~$u$."
The sentence cites nothing; that it rests on the comparisons of depths and positions
expressing what they say is a reading.
Paper uses: Lax238815.PolynomialSize.comparisons_express -/
theorem RunsTree.step11 (M : ATM) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (P : Aux M → Cell N → Prop)
    (h1 : (expandBy (configTree N) P).Models (phi1 M))
    (h2 : (expandBy (configTree N) P).Models (phi2 M N))
    (h3 : (expandBy (configTree N) P).Models (phi3 M))
    (h4 : (expandBy (configTree N) P).Models (phi4 M N))
    (h5 : (expandBy (configTree N) P).Models (phi5 M u N))
    (h6 : (expandBy (configTree N) P).Models (phi6 M u N)) :
    RunsTree.Encodes P [] (M.initial u) := by
  rw [RunsTree.models_phi1] at h1
  rw [RunsTree.models_phi2] at h2
  rw [RunsTree.models_phi3] at h3
  rw [RunsTree.models_phi4] at h4
  rw [RunsTree.models_phi5 P u hu] at h5
  rw [RunsTree.models_phi6 P u hu] at h6
  intro x hx
  have hd : x.depth = 0 := by
    show x.w.length = 0
    rw [hx]
    rfl
  obtain ⟨x₀, hx₀w, hx₀p⟩ :=
    ConfigTreeFacts.exists_cell (N := N) [] (Nat.two_pow_pos N) 0 (Nat.two_pow_pos N)
  have hd₀ : x₀.depth = 0 := by
    show x₀.w.length = 0
    rw [hx₀w]
    rfl
  obtain ⟨hH₀, hQ₀⟩ := h4 x₀ hd₀ hx₀p
  have hzero : x.position = 0 → x = x₀ := fun hp =>
    ConfigTreeFacts.cell_ext x x₀ (hx.trans hx₀w.symm) (hp.trans hx₀p.symm)
  have hHiff : P .H x ↔ x.position = 0 := by
    constructor
    · intro hHx
      by_contra hne
      exact h2 x₀ x (hx₀w.trans hx.symm) (by omega) ⟨hH₀, hHx⟩
    · intro hp
      rw [hzero hp]
      exact hH₀
  have htape : ∀ p : ℕ, (M.initial u).tape (p : ℤ) = u.getD p M.blank := by
    intro p
    simp [ATM.initial]
  have hhead : (M.initial u).head = 0 := rfl
  refine ⟨fun a => ?_, ?_, fun q => ?_⟩
  · obtain ⟨a₀, -, huniq⟩ := h1 x
    have hlet : P (.A ((M.initial u).tape x.position)) x := by
      rw [htape]
      by_cases hlt : x.position < u.length
      · have h := h5 ⟨x.position, hlt⟩ x hd rfl
        rw [RunsTree.getD_lt _ _ _ hlt]
        exact h
      · rw [RunsTree.getD_ge _ _ _ (not_lt.mp hlt)]
        exact h6 x hd (not_lt.mp hlt)
    constructor
    · intro ha
      have e1 : a = a₀ := by_contra fun h => huniq a h ha
      have e2 : (M.initial u).tape x.position = a₀ := by_contra fun h => huniq _ h hlet
      exact e1.trans e2.symm
    · intro ha
      rw [ha]
      exact hlet
  · rw [hHiff, hhead]
    exact Nat.cast_eq_zero.symm
  · constructor
    · intro hq
      have hp := hHiff.mp ((h3 x).1.mpr ⟨q, hq⟩)
      have hQx : P (.Q M.init) x := by
        rw [hzero hp]
        exact hQ₀
      refine ⟨by rw [hhead, hp]; rfl, ?_⟩
      by_contra hne
      exact (h3 x).2 q M.init hne ⟨hq, hQx⟩
    · rintro ⟨hp, rfl⟩
      rw [hhead] at hp
      rw [hzero (Nat.cast_eq_zero.mp hp)]
      exact hQ₀

/-- Paper: "Let~$w$ encode a non-halting configuration~$c$ reached after $|w|$~steps,
whose head is in state~$q$ on cell~$p$, reading~$a$.
Then $|w| < 2^{\rmN}{-}1$, and for the cells~$\elx$ of~$w$, $\ely_0$ of~$w0$
and~$\ely_1$ of~$w1$ of position~$p$, we have
$\strA' \models \fDown(\elx, \ely_j)$, with $\ely_0 \in \pL$
and~$\ely_1 \notin \pL$."
The sentence cites nothing; that the bound on `|w|` and the existence of the cells rest on
the normalisation passage (`fits`), and that `Down` is read through the comparisons, is a
reading.
Paper uses: Lax238815.Normalisation.fits, Lax238815.PolynomialSize.comparisons_express -/
theorem RunsTree.step12 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (P : Aux M → Cell N → Prop) (w : List Bool) (c : M.Config)
    (hreach : M.ReachIn w.length (M.initial u) c) (hc : ¬ M.Halting c.state) :
    w.length < 2 ^ N - 1 ∧ RunsTree.DownCells P w c := by
  obtain ⟨hlast, h0, h1⟩ := Lax238815.Normalisation.fits M t₁ t₂ rej hM u N hu hN _ _ hreach
  have hlen := hN _ _ hreach
  have hlt : w.length < 2 ^ N - 1 := by
    by_contra hge
    exact hc (hlast (by omega))
  obtain ⟨p, hp, hpN⟩ := RunsTree.head_range _ h0 h1
  obtain ⟨x, hxw, hxp⟩ := ConfigTreeFacts.exists_cell (N := N) w hlen p hpN
  have hlen' : ∀ b : Bool, (w ++ [b]).length < 2 ^ N := by
    intro b
    rw [List.length_append, List.length_singleton]
    omega
  obtain ⟨y₀, hy₀w, hy₀p⟩ := ConfigTreeFacts.exists_cell (N := N) (w ++ [false]) (hlen' false) p hpN
  obtain ⟨y₁, hy₁w, hy₁p⟩ := ConfigTreeFacts.exists_cell (N := N) (w ++ [true]) (hlen' true) p hpN
  refine ⟨hlt, x, y₀, y₁, hxw, hy₀w, hy₁w, by rw [hxp]; exact hp, by rw [hy₀p]; exact hp,
    by rw [hy₁p]; exact hp, ?_, ?_, ?_, ?_⟩
  · simp only [Term.x, Term.y]
    rw [RunsTree.sat_down]
    exact ⟨⟨false, by rw [show (asg x y₀ .y).w = y₀.w from rfl, hy₀w, ← hxw]; rfl⟩,
      hy₀p.trans hxp.symm⟩
  · simp only [Term.x, Term.y]
    rw [RunsTree.sat_down]
    exact ⟨⟨true, by rw [show (asg x y₁ .y).w = y₁.w from rfl, hy₁w, ← hxw]; rfl⟩,
      hy₁p.trans hxp.symm⟩
  · simp only [Term.y]
    rw [RunsTree.sat_L]
    show y₀.w.getLast? = some false
    rw [hy₀w]
    simp
  · simp only [Term.y]
    rw [RunsTree.sat_L]
    show ¬ y₁.w.getLast? = some false
    rw [hy₁w]
    simp

/-- Paper: "If $\strA' \models \psi_t(\ely_j)$ for a transition~$t$, then $wj$
encodes~$t(c)$: $\psi_t$ fixes the letter of~$\ely_j$ and, by its guard, the
cell receiving the head with its state; $\Phi_1$--$\Phi_3$ exclude further
letters, heads, and states; and $\Phi_7$ fixes the remaining letters."
The sentence cites nothing; that it rests on the comparisons of depths and positions
expressing what they say is a reading.
Paper uses: Lax238815.PolynomialSize.comparisons_express -/
theorem RunsTree.step13 (M : ATM) (N : ℕ) (P : Aux M → Cell N → Prop)
    (h1 : (expandBy (configTree N) P).Models (phi1 M))
    (h2 : (expandBy (configTree N) P).Models (phi2 M N))
    (h3 : (expandBy (configTree N) P).Models (phi3 M))
    (h7 : (expandBy (configTree N) P).Models (phi7 M N))
    (w : List Bool) (c : M.Config) (b : Bool) (t : M.Transition) (g : Var → Cell N)
    (hc : RunsTree.Encodes P w c) (hy : (g .y).w = w ++ [b])
    (hp : ((g .y).position : ℤ) = c.head)
    (hψ : (expandBy (configTree N) P).Sat g (psi N t)) :
    RunsTree.Encodes P (w ++ [b]) (c.apply t) := by
  rw [RunsTree.models_phi1] at h1
  rw [RunsTree.models_phi2] at h2
  rw [RunsTree.models_phi3] at h3
  rw [RunsTree.models_phi7] at h7
  have hwlen : (w ++ [b]).length < 2 ^ N := hy ▸ (g .y).hw
  have hwlen' : w.length < 2 ^ N := by
    rw [List.length_append, List.length_singleton] at hwlen
    omega
  have hposy := ConfigTreeFacts.position_lt (g .y)
  have huniqH : ∀ z z' : Cell N, z.w = z'.w → P .H z → P .H z' →
      z.position = z'.position := by
    intro z z' hw hz hz'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h2 z z' hw hlt ⟨hz, hz'⟩
    · exact h2 z' z hw.symm hlt ⟨hz', hz⟩
  have huniqA : ∀ (z : Cell N) (a a' : M.Letter), P (.A a) z → P (.A a') z → a = a' := by
    intro z a a' ha ha'
    obtain ⟨a₀, -, huniq⟩ := h1 z
    have e1 : a = a₀ := by_contra fun h => huniq a h ha
    have e2 : a' = a₀ := by_contra fun h => huniq a' h ha'
    exact e1.trans e2.symm
  have huniqQ : ∀ (z : Cell N) (q q' : M.State), P (.Q q) z → P (.Q q') z → q = q' :=
    fun z q q' hq hq' => by_contra fun h => (h3 z).2 q q' h ⟨hq, hq'⟩
  have hkey : P (.A t.2.1) (g .y) ∧ ∃ z₀ : Cell N, z₀.w = w ++ [b] ∧
      (z₀.position : ℤ) = (c.apply t).head ∧ P .H z₀ ∧ P (.Q t.1) z₀ := by
    obtain ⟨q', a', d⟩ := t
    cases d
    · rw [RunsTree.sat_psi_left] at hψ
      obtain ⟨hA, hne, hall⟩ := hψ
      obtain ⟨z₀, hz₀w, hz₀p⟩ := ConfigTreeFacts.exists_cell (N := N) (w ++ [b]) hwlen
        ((g .y).position - 1) (by omega)
      obtain ⟨hH, hQ⟩ := hall z₀ (hz₀w.trans hy.symm) (by omega)
      refine ⟨hA, z₀, hz₀w, ?_, hH, hQ⟩
      show (z₀.position : ℤ) = c.head - 1
      omega
    · rw [RunsTree.sat_psi_right] at hψ
      obtain ⟨hA, hne, hall⟩ := hψ
      obtain ⟨z₀, hz₀w, hz₀p⟩ := ConfigTreeFacts.exists_cell (N := N) (w ++ [b]) hwlen
        ((g .y).position + 1) (by omega)
      obtain ⟨hH, hQ⟩ := hall z₀ (hz₀w.trans hy.symm) hz₀p
      refine ⟨hA, z₀, hz₀w, ?_, hH, hQ⟩
      show (z₀.position : ℤ) = c.head + 1
      omega
  obtain ⟨hAy, z₀, hz₀w, hz₀p, hHz₀, hQz₀⟩ := hkey
  intro z hz
  have hzz₀ : z.position = z₀.position → z = z₀ := fun e =>
    ConfigTreeFacts.cell_ext z z₀ (hz.trans hz₀w.symm) e
  refine ⟨fun a => ?_, ?_, fun q => ?_⟩
  · have hlet : P (.A ((c.apply t).tape z.position)) z := by
      by_cases hzp : (z.position : ℤ) = c.head
      · have hzy : z = g .y := ConfigTreeFacts.cell_ext z (g .y) (hz.trans hy.symm) (by omega)
        have htape : (c.apply t).tape (z.position : ℤ) = t.2.1 := by
          rw [hzp]
          exact Function.update_self _ _ _
        rw [htape, hzy]
        exact hAy
      · obtain ⟨x', hx'w, hx'p⟩ :=
          ConfigTreeFacts.exists_cell (N := N) w hwlen' z.position (ConfigTreeFacts.position_lt z)
        obtain ⟨hA', hH', -⟩ := hc x' hx'w
        have hnH : ¬ P .H x' := fun h => hzp (by rw [← hx'p]; exact hH'.mp h)
        have htape : (c.apply t).tape (z.position : ℤ) = c.tape (x'.position : ℤ) := by
          rw [hx'p]
          exact Function.update_of_ne hzp _ _
        rw [htape]
        exact (h7 x' z ⟨b, by rw [hz, hx'w]⟩ hx'p.symm hnH _).mp ((hA' _).mpr rfl)
    constructor
    · intro ha
      exact huniqA z _ _ ha hlet
    · intro ha
      rw [ha]
      exact hlet
  · constructor
    · intro hH
      rw [huniqH z z₀ (hz.trans hz₀w.symm) hH hHz₀]
      exact hz₀p
    · intro hpz
      rw [hzz₀ (by omega)]
      exact hHz₀
  · constructor
    · intro hq
      have hpos := huniqH z z₀ (hz.trans hz₀w.symm) ((h3 z).1.mpr ⟨q, hq⟩) hHz₀
      have hQz : P (.Q t.1) z := by
        rw [hzz₀ hpos]
        exact hQz₀
      exact ⟨by rw [hpos]; exact hz₀p, huniqQ z q t.1 hq hQz⟩
    · rintro ⟨hpz, rfl⟩
      rw [hzz₀ (by omega)]
      exact hQz₀

/-- Paper: "Thus if $q$ is universal, $\Phi^{\forall}_{q,a}$ makes $w0$ and~$w1$ encode
$t^1_{q,a}(c)$ and~$t^2_{q,a}(c)$, \ie all successors of~$c$; if $q$ is
existential, $\Phi^{\exists}_{q,a}$ makes $w0$ encode a successor of~$c$."
(all but the clause "\ie all successors of~$c$", which is `RunsTree.step15`)
Paper uses: none -/
theorem RunsTree.step14 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (P : Aux M → Cell N → Prop)
    (hdown : ∀ (w : List Bool) (c : M.Config), M.ReachIn w.length (M.initial u) c →
      ¬ M.Halting c.state → w.length < 2 ^ N - 1 ∧ RunsTree.DownCells P w c)
    (hpsi : ∀ (w : List Bool) (c : M.Config) (b : Bool) (t : M.Transition)
      (g : Var → Cell N), RunsTree.Encodes P w c → (g .y).w = w ++ [b] →
      ((g .y).position : ℤ) = c.head → (expandBy (configTree N) P).Sat g (psi N t) →
      RunsTree.Encodes P (w ++ [b]) (c.apply t))
    (hex : ∀ (q : M.State) (a : M.Letter), M.kind q = .existential →
      (expandBy (configTree N) P).Models (phiEx N q a (t₁ q a) (t₂ q a)))
    (hall : ∀ (q : M.State) (a : M.Letter), M.kind q = .universal →
      (expandBy (configTree N) P).Models (phiAll N q a (t₁ q a) (t₂ q a))) :
    (∀ (w : List Bool) (c : M.Config), RunsTree.Encodes P w c →
      M.ReachIn w.length (M.initial u) c → M.kind c.state = .universal →
      RunsTree.Encodes P (w ++ [false]) (c.apply (t₁ c.state c.scanned)) ∧
        RunsTree.Encodes P (w ++ [true]) (c.apply (t₂ c.state c.scanned))) ∧
    (∀ (w : List Bool) (c : M.Config), RunsTree.Encodes P w c →
      M.ReachIn w.length (M.initial u) c → M.kind c.state = .existential →
      ∃ c' : M.Config, M.Step c c' ∧ RunsTree.Encodes P (w ++ [false]) c') := by
  refine ⟨?_, ?_⟩
  · intro w c hc hreach hU
    have hnh := RunsTree.not_halting_of_universal M c.state hU
    obtain ⟨_, x, y₀, y₁, hxw, hy₀w, hy₁w, hxp, hy₀p, hy₁p, hD₀, hD₁, hL₀, hL₁⟩ :=
      hdown w c hreach hnh
    obtain ⟨hA, hH, hQ⟩ := hc x hxw
    have hAx : P (.A c.scanned) x := (hA _).mpr (by rw [hxp]; rfl)
    have hQx : P (.Q c.state) x := (hQ _).mpr ⟨hxp, rfl⟩
    have hHx : P .H x := hH.mpr hxp
    have hΦ := (RunsTree.models_phiAll P c.state c.scanned _ _).mp (hall c.state c.scanned hU)
    have e₀ := (hΦ (asg x y₀) hAx hQx hHx hD₀).1 hL₀
    have e₁ := (hΦ (asg x y₁) hAx hQx hHx hD₁).2 hL₁
    exact ⟨hpsi w c false _ (asg x y₀) hc hy₀w hy₀p e₀,
      hpsi w c true _ (asg x y₁) hc hy₁w hy₁p e₁⟩
  · intro w c hc hreach hE
    have hnh := RunsTree.not_halting_of_existential M c.state hE
    obtain ⟨_, x, y₀, _, hxw, hy₀w, _, hxp, hy₀p, _, hD₀, _, hL₀, _⟩ := hdown w c hreach hnh
    obtain ⟨hA, hH, hQ⟩ := hc x hxw
    have hAx : P (.A c.scanned) x := (hA _).mpr (by rw [hxp]; rfl)
    have hQx : P (.Q c.state) x := (hQ _).mpr ⟨hxp, rfl⟩
    have hHx : P .H x := hH.mpr hxp
    have hΦ := (RunsTree.models_phiEx P c.state c.scanned _ _).mp (hex c.state c.scanned hE)
    obtain ⟨hs1, hs2⟩ := RunsTree.step_both M t₁ t₂ rej hM c hnh
    rcases hΦ (asg x y₀) hAx hQx hHx hD₀ hL₀ with e | e
    · exact ⟨_, hs1, hpsi w c false _ (asg x y₀) hc hy₀w hy₀p e⟩
    · exact ⟨_, hs2, hpsi w c false _ (asg x y₀) hc hy₀w hy₀p e⟩

/-- The two configurations `t¹(c)` and `t²(c)` are all successors of a non-halting
configuration `c`.

Paper: "[...] $t^1_{q,a}(c)$ and~$t^2_{q,a}(c)$, \ie all successors of~$c$ [...]"
Paper uses: none -/
theorem RunsTree.step15 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (c c' : M.Config) (hc : ¬ M.Halting c.state)
    (hstep : M.Step c c') :
    c' = c.apply (t₁ c.state c.scanned) ∨ c' = c.apply (t₂ c.state c.scanned) := by
  obtain ⟨_, t, ht, rfl⟩ := hstep
  rw [(hM.two c.state c.scanned hc).1] at ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Not in the paper: by its definition, the set `R` contains the root, both children of
its members that encode universal configurations, and the left child of its members that
encode existential ones.
Paper uses: none -/
theorem RunsTree.R_closed (M : ATM) (N : ℕ) (P : Aux M → Cell N → Prop) :
    RunsTree.R P [] ∧
    (∀ (w : List Bool) (c : M.Config), RunsTree.R P w → RunsTree.Encodes P w c →
      M.kind c.state = .universal →
      RunsTree.R P (w ++ [false]) ∧ RunsTree.R P (w ++ [true])) ∧
    (∀ (w : List Bool) (c : M.Config), RunsTree.R P w → RunsTree.Encodes P w c →
      M.kind c.state = .existential → RunsTree.R P (w ++ [false])) := by
  refine ⟨fun _ h0 _ _ => h0, fun w c hw hc hU => ⟨fun S h0 hu he => ?_, fun S h0 hu he => ?_⟩,
    fun w c hw hc hE S h0 hu he => ?_⟩
  · exact (hu w c (hw S h0 hu he) hc hU).1
  · exact (hu w c (hw S h0 hu he) hc hU).2
  · exact he w c (hw S h0 hu he) hc hE

/-- Paper: "By the above, every $w \in \rmR$ encodes a configuration~$c_w$ reached from
the initial one after $|w|$~steps; in particular, $c_w$ is halting
if~$|w| = 2^{\rmN}{-}1$." (the first clause)
The sentence says only "By the above"; listing `fits` is a reading. It is needed because a
word may encode several configurations (see `RunsTree.Encodes`): passing from a member of
`R` that encodes a universal (existential) configuration to its children needs that the
state of the reached configuration `c_w` is the one read off the head cell of `w`, and that
cell exists because the head stays on the cells `0, …, 2^N - 1`.
Paper uses: Lax238815.Normalisation.fits -/
theorem RunsTree.step16 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (P : Aux M → Cell N → Prop)
    (hroot : RunsTree.Encodes P [] (M.initial u))
    (huniv : ∀ (w : List Bool) (c : M.Config), RunsTree.Encodes P w c →
      M.ReachIn w.length (M.initial u) c → M.kind c.state = .universal →
      RunsTree.Encodes P (w ++ [false]) (c.apply (t₁ c.state c.scanned)) ∧
        RunsTree.Encodes P (w ++ [true]) (c.apply (t₂ c.state c.scanned)))
    (hexi : ∀ (w : List Bool) (c : M.Config), RunsTree.Encodes P w c →
      M.ReachIn w.length (M.initial u) c → M.kind c.state = .existential →
      ∃ c' : M.Config, M.Step c c' ∧ RunsTree.Encodes P (w ++ [false]) c') :
    ∀ w : List Bool, RunsTree.R P w →
      ∃ c : M.Config, RunsTree.Encodes P w c ∧ M.ReachIn w.length (M.initial u) c := by
  have hstate : ∀ (v : List Bool) (c c' : M.Config), RunsTree.Encodes P v c →
      M.ReachIn v.length (M.initial u) c → RunsTree.Encodes P v c' → c'.state = c.state := by
    intro v c c' hc hreach hc'
    obtain ⟨-, h0, h1⟩ := Lax238815.Normalisation.fits M t₁ t₂ rej hM u N hu hN _ _ hreach
    obtain ⟨p, hp, hpN⟩ := RunsTree.head_range _ h0 h1
    obtain ⟨x, hxw, hxp⟩ := ConfigTreeFacts.exists_cell (N := N) v (hN _ _ hreach) p hpN
    have hQ : P (.Q c.state) x := ((hc x hxw).2.2 _).mpr ⟨by rw [hxp]; exact hp, rfl⟩
    exact (((hc' x hxw).2.2 _).mp hQ).2.symm
  have hlen : ∀ (v : List Bool) (b : Bool), (v ++ [b]).length = v.length + 1 := by
    intro v b
    rw [List.length_append, List.length_singleton]
  intro w hw
  refine hw {v | ∃ c : M.Config, RunsTree.Encodes P v c ∧
    M.ReachIn v.length (M.initial u) c} ⟨_, hroot, ATM.ReachIn.zero _⟩ ?_ ?_
  · rintro v c' ⟨c, hc, hreach⟩ hc' hU
    rw [hstate v c c' hc hreach hc'] at hU
    obtain ⟨e0, e1⟩ := huniv v c hc hreach hU
    obtain ⟨hs1, hs2⟩ :=
      RunsTree.step_both M t₁ t₂ rej hM c (RunsTree.not_halting_of_universal M _ hU)
    exact ⟨⟨_, e0, by rw [hlen]; exact ATM.ReachIn.succ hreach hs1⟩,
      ⟨_, e1, by rw [hlen]; exact ATM.ReachIn.succ hreach hs2⟩⟩
  · rintro v c' ⟨c, hc, hreach⟩ hc' hE
    rw [hstate v c c' hc hreach hc'] at hE
    obtain ⟨c'', hstep, e⟩ := hexi v c hc hreach hE
    exact ⟨c'', e, by rw [hlen]; exact ATM.ReachIn.succ hreach hstep⟩

/-- Paper: "By the above, every $w \in \rmR$ encodes a configuration~$c_w$ reached from
the initial one after $|w|$~steps; in particular, $c_w$ is halting
if~$|w| = 2^{\rmN}{-}1$." (the second clause)
The sentence cites nothing; that it rests on the configurations reached after `2^N - 1`
steps being halting, from the normalisation passage, is a reading.
Paper uses: Lax238815.Normalisation.fits -/
theorem RunsTree.step17 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (w : List Bool) (c : M.Config) (hreach : M.ReachIn w.length (M.initial u) c)
    (hw : w.length = 2 ^ N - 1) :
    M.Halting c.state := by
  exact (Lax238815.Normalisation.fits M t₁ t₂ rej hM u N hu hN _ _ hreach).1 hw

/-- Paper: "[...] if $c_w$ is halting, it is not rejecting by~$\Phi_8$ [...]"
The sentence cites only `Φ₈`; listing `fits` is a reading: `fits` gives the cell of `w`
under the head of `c`, which carries `Q` of the state of `c` because `w` encodes `c`.
Paper uses: Lax238815.Normalisation.fits -/
theorem RunsTree.step18 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N)
    (P : Aux M → Cell N → Prop)
    (h8 : (expandBy (configTree N) P).Models (phi8 M rej))
    (w : List Bool) (c : M.Config) (hc : RunsTree.Encodes P w c)
    (hreach : M.ReachIn w.length (M.initial u) c) :
    M.kind c.state ≠ .rejecting := by
  rw [RunsTree.models_phi8] at h8
  obtain ⟨-, h0, h1⟩ := Lax238815.Normalisation.fits M t₁ t₂ rej hM u N hu hN _ _ hreach
  obtain ⟨p, hp, hpN⟩ := RunsTree.head_range _ h0 h1
  obtain ⟨x, hxw, hxp⟩ := ConfigTreeFacts.exists_cell (N := N) w (hN _ _ hreach) p hpN
  have hQ : P (.Q c.state) x := ((hc x hxw).2.2 _).mpr ⟨by rw [hxp]; exact hp, rfl⟩
  intro hk
  rw [(hM.rej_only _).mp hk] at hQ
  exact h8 x hQ

/--
---
conclusion: Lax238815.RunsTree.runs_tree
assumptions:
  - Lax238815.Normalisation.fits
  - Lax238815.PolynomialSize.comparisons_express
---
From left to right, the configurations of the tree are labelled top-down by accepting
configurations of the machine or by junk, and the expansion encoding the labels satisfies
every conjunct of `φ_{M,u}`. From right to left, the configurations of the tree reached from
the root through both children of universal and the left child of existential configurations
encode configurations of the machine, which are accepting by induction from the deepest ones
upwards.
-/
theorem RunsTree (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N) :
    M.Accepts u ↔
      ∃ P : Aux M → Cell N → Prop,
        (expandBy (configTree N) P).Models (phiRun M t₁ t₂ rej u N) := by
  -- paper: "We identify a prefix w with the configuration {ww' : |w'| = N} of 𝔄, whose
  -- children are w0, the left one, and w1."
  -- (a configuration of the tree is a word `w`; its children are `w ++ [false]`, the left
  -- one, and `w ++ [true]`)
  -- paper: "In an expansion of 𝔄 by σ_aux, the configuration w encodes a configuration c
  -- of M if the only predicates of σ_aux holding in cells of w are A_a in the cell of each
  -- position i, where a is the i-th letter of c, and H and Q_q in the cell of position p,
  -- where the head of c is on cell p in state q."
  -- (this is `RunsTree.Encodes`)
  constructor
  · -- paper: "(⇒) Let M accept u."
    intro hacc
    -- paper: "Top-down, we assign to each configuration w of 𝔄 either an accepting
    -- configuration c_w of M, or the label junk together with a sequence of letters."
    -- (the assignment is `RunsTree.assign`; that every c_w is accepting is `haccw`, after the
    -- cases)
    -- paper: "The root gets the initial configuration, which is accepting."
    have hroot : Lax238815Proofs.RunsTree.assign t₁ t₂ u [] = Sum.inl (M.initial u) := rfl
    have hinit : M.Accepting (M.initial u) := hacc
    -- paper: "Every c_w below will be reached from it after |w| steps."
    have hreach : ∀ (w : List Bool) (c : M.Config),
        Lax238815Proofs.RunsTree.assign t₁ t₂ u w = Sum.inl c →
        M.ReachIn w.length (M.initial u) c :=
      Lax238815Proofs.RunsTree.step1 M t₁ t₂ rej hM u
    -- (the three cases below are the three cases of `RunsTree.child`, in this order; the
    -- steps assert what the paper asserts inside them)
    -- paper: "Let c_w be non-halting, so that |w| < 2^N - 1, with state q and letter a under
    -- the head."
    -- (no step: the bound holds, by `step1` and the normalisation passage, as proved in
    -- `step12` for the other direction; it makes w0 and w1 configurations of the tree. The
    -- assignment is defined on all words, and the formulas speak only of cells that exist,
    -- so the bound is not used here)
    -- paper: "If q is universal, then t¹_{q,a}(c_w) and t²_{q,a}(c_w) are accepting, and we
    -- assign them to w0 and w1, respectively."
    have huniv : ∀ c : M.Config, M.Accepting c → M.kind c.state = .universal →
        M.Accepting (c.apply (t₁ c.state c.scanned)) ∧
          M.Accepting (c.apply (t₂ c.state c.scanned)) :=
      Lax238815Proofs.RunsTree.step2 M t₁ t₂ rej hM
    -- paper: "If q is existential, then t(c_w) is accepting for some t ∈ {t¹_{q,a}, t²_{q,a}};
    -- we assign it to w0, and declare w1 and all configurations below it junk, carrying the
    -- letters of c_w."
    have hexi : ∀ c : M.Config, M.Accepting c → M.kind c.state = .existential →
        ∃ t : M.Transition, (t = t₁ c.state c.scanned ∨ t = t₂ c.state c.scanned) ∧
          M.Accepting (c.apply t) :=
      Lax238815Proofs.RunsTree.step3 M t₁ t₂ rej hM
    -- paper: "If c_w is halting, all configurations below w, if any, are junk carrying the
    -- letters of c_w."
    -- (by the definition of the assignment)
    -- (the claim "an accepting configuration c_w" of the sentence "Top-down, we assign …",
    -- which rests on the root and the two cases)
    have haccw : ∀ (w : List Bool) (c : M.Config),
        Lax238815Proofs.RunsTree.assign t₁ t₂ u w = Sum.inl c → M.Accepting c :=
      Lax238815Proofs.RunsTree.step4 M t₁ t₂ u hroot hinit huniv hexi
    -- every c_w is accepting and reached after |w| steps
    have hinv : ∀ (w : List Bool) (c : M.Config),
        Lax238815Proofs.RunsTree.assign t₁ t₂ u w = Sum.inl c →
        M.Accepting c ∧ M.ReachIn w.length (M.initial u) c :=
      fun w c h => ⟨haccw w c h, hreach w c h⟩
    -- paper: "We expand 𝔄 so that every w encodes its c_w, while junk configurations carry
    -- their letters, but neither head nor state."
    obtain ⟨P, henc, hjunk⟩ : ∃ P : Aux M → Cell N → Prop,
        (∀ (w : List Bool) (c : M.Config),
          Lax238815Proofs.RunsTree.assign t₁ t₂ u w = Sum.inl c →
          Lax238815Proofs.RunsTree.Encodes P w c) ∧
        (∀ (w : List Bool) (τ : ℤ → M.Letter),
          Lax238815Proofs.RunsTree.assign t₁ t₂ u w = Sum.inr τ →
          Lax238815Proofs.RunsTree.Junk P w τ) :=
      Lax238815Proofs.RunsTree.step5 M t₁ t₂ u N
    -- paper: "Then Φ₁–Φ₆ hold by construction, and Φ₈ holds as no c_w is rejecting."
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :
        (expandBy (configTree N) P).Models (phi1 M) ∧
          (expandBy (configTree N) P).Models (phi2 M N) ∧
          (expandBy (configTree N) P).Models (phi3 M) ∧
          (expandBy (configTree N) P).Models (phi4 M N) ∧
          (expandBy (configTree N) P).Models (phi5 M u N) ∧
          (expandBy (configTree N) P).Models (phi6 M u N) :=
      Lax238815Proofs.RunsTree.step6 M t₁ t₂ u N hu P hroot henc hjunk
    -- (the clause "Φ₈ holds as no c_w is rejecting" of the same sentence)
    have h8 : (expandBy (configTree N) P).Models (phi8 M rej) :=
      Lax238815Proofs.RunsTree.step7 M t₁ t₂ rej hM u N P henc hjunk hinv
    -- paper: "For Φ₇, note that the letters of c_w and of the configurations assigned to the
    -- children of w differ at most in the cell under the head of c_w, and that junk copies
    -- the letters of its parent."
    have h7 : (expandBy (configTree N) P).Models (phi7 M N) :=
      Lax238815Proofs.RunsTree.step8 M t₁ t₂ u N P henc hjunk
    -- paper: "Finally, heads occur only in configurations w with c_w defined, and if c_w is
    -- non-halting, the non-junk children of w encode the successors of c_w prescribed above."
    -- (the first clause is `hjunk` of `step5`: junk configurations carry no head)
    have hchild : ∀ (w : List Bool) (c : M.Config),
        Lax238815Proofs.RunsTree.assign t₁ t₂ u w = Sum.inl c →
        (M.kind c.state = .universal →
          Lax238815Proofs.RunsTree.assign t₁ t₂ u (w ++ [false]) =
              Sum.inl (c.apply (t₁ c.state c.scanned)) ∧
            Lax238815Proofs.RunsTree.assign t₁ t₂ u (w ++ [true]) =
              Sum.inl (c.apply (t₂ c.state c.scanned))) ∧
        (M.kind c.state = .existential →
          ∃ t : M.Transition, (t = t₁ c.state c.scanned ∨ t = t₂ c.state c.scanned) ∧
            Lax238815Proofs.RunsTree.assign t₁ t₂ u (w ++ [false]) = Sum.inl (c.apply t)) :=
      Lax238815Proofs.RunsTree.step9 M t₁ t₂ u
    -- paper: "As the head never leaves the cells 0, …, 2^N - 1, the cells receiving the heads
    -- exist, so all Φ^∃_{q,a} and Φ^∀_{q,a} hold."
    obtain ⟨hex, hall⟩ :
        (∀ (q : M.State) (a : M.Letter), M.kind q = .existential →
          (expandBy (configTree N) P).Models (phiEx N q a (t₁ q a) (t₂ q a))) ∧
        (∀ (q : M.State) (a : M.Letter), M.kind q = .universal →
          (expandBy (configTree N) P).Models (phiAll N q a (t₁ q a) (t₂ q a))) :=
      Lax238815Proofs.RunsTree.step10 M t₁ t₂ rej hM u N hu hN P henc hjunk hinv hchild
    -- not in the paper: the sentence is the conjunction of the parts shown to hold
    exact ⟨P, (Lax238815Proofs.RunsTree.models_phiRun M t₁ t₂ rej u N
      (expandBy (configTree N) P)).mpr ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hex, hall⟩⟩
  · -- paper: "(⇐) Let an expansion 𝔄' of 𝔄 satisfy φ_{M,u}."
    rintro ⟨P, hφ⟩
    -- not in the paper: the expansion satisfies each conjunct of the sentence
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hex, hall⟩ :=
      (Lax238815Proofs.RunsTree.models_phiRun M t₁ t₂ rej u N
        (expandBy (configTree N) P)).mp hφ
    -- paper: "By Φ₁–Φ₆, the root encodes the initial configuration of M on u."
    have hroot : Lax238815Proofs.RunsTree.Encodes P [] (M.initial u) :=
      Lax238815Proofs.RunsTree.step11 M u N hu P h1 h2 h3 h4 h5 h6
    -- paper: "Let w encode a non-halting configuration c reached after |w| steps, whose head
    -- is in state q on cell p, reading a."
    -- (no step: w and c are universally quantified in the next three steps, each with the
    -- hypotheses on them that it needs)
    -- paper: "Then |w| < 2^N - 1, and for the cells x of w, y₀ of w0 and y₁ of w1 of position
    -- p, we have 𝔄' ⊨ Down(x, y_j), with y₀ ∈ L and y₁ ∉ L."
    have hdown : ∀ (w : List Bool) (c : M.Config), M.ReachIn w.length (M.initial u) c →
        ¬ M.Halting c.state →
        w.length < 2 ^ N - 1 ∧ Lax238815Proofs.RunsTree.DownCells P w c :=
      Lax238815Proofs.RunsTree.step12 M t₁ t₂ rej hM u N hu hN P
    -- paper: "If 𝔄' ⊨ ψ_t(y_j) for a transition t, then wj encodes t(c): ψ_t fixes the letter
    -- of y_j and, by its guard, the cell receiving the head with its state; Φ₁–Φ₃ exclude
    -- further letters, heads, and states; and Φ₇ fixes the remaining letters."
    have hpsi : ∀ (w : List Bool) (c : M.Config) (b : Bool) (t : M.Transition)
        (g : Var → Cell N), Lax238815Proofs.RunsTree.Encodes P w c → (g .y).w = w ++ [b] →
        ((g .y).position : ℤ) = c.head → (expandBy (configTree N) P).Sat g (psi N t) →
        Lax238815Proofs.RunsTree.Encodes P (w ++ [b]) (c.apply t) :=
      Lax238815Proofs.RunsTree.step13 M N P h1 h2 h3 h7
    -- paper: "Thus if q is universal, Φ^∀_{q,a} makes w0 and w1 encode t¹_{q,a}(c) and
    -- t²_{q,a}(c), i.e. all successors of c; if q is existential, Φ^∃_{q,a} makes w0 encode a
    -- successor of c."
    obtain ⟨huniv, hexi⟩ :
        (∀ (w : List Bool) (c : M.Config), Lax238815Proofs.RunsTree.Encodes P w c →
          M.ReachIn w.length (M.initial u) c → M.kind c.state = .universal →
          Lax238815Proofs.RunsTree.Encodes P (w ++ [false])
              (c.apply (t₁ c.state c.scanned)) ∧
            Lax238815Proofs.RunsTree.Encodes P (w ++ [true])
              (c.apply (t₂ c.state c.scanned))) ∧
        (∀ (w : List Bool) (c : M.Config), Lax238815Proofs.RunsTree.Encodes P w c →
          M.ReachIn w.length (M.initial u) c → M.kind c.state = .existential →
          ∃ c' : M.Config, M.Step c c' ∧
            Lax238815Proofs.RunsTree.Encodes P (w ++ [false]) c') :=
      Lax238815Proofs.RunsTree.step14 M t₁ t₂ rej hM u N P hdown hpsi hex hall
    -- (the clause "i.e. all successors of c" of the same sentence)
    have hsucc : ∀ c c' : M.Config, ¬ M.Halting c.state → M.Step c c' →
        c' = c.apply (t₁ c.state c.scanned) ∨ c' = c.apply (t₂ c.state c.scanned) :=
      Lax238815Proofs.RunsTree.step15 M t₁ t₂ rej hM
    -- paper: "Let R collect the configurations of 𝔄 reachable from the root by passing from
    -- those encoding universal configurations to both children, and from those encoding
    -- existential ones to the left child."
    -- (this is `RunsTree.R P`)
    -- not in the paper: R contains the root and is closed under the two passages
    obtain ⟨hRroot, hRuniv, hRexi⟩ :
        Lax238815Proofs.RunsTree.R P [] ∧
        (∀ (w : List Bool) (c : M.Config), Lax238815Proofs.RunsTree.R P w →
          Lax238815Proofs.RunsTree.Encodes P w c → M.kind c.state = .universal →
          Lax238815Proofs.RunsTree.R P (w ++ [false]) ∧
            Lax238815Proofs.RunsTree.R P (w ++ [true])) ∧
        (∀ (w : List Bool) (c : M.Config), Lax238815Proofs.RunsTree.R P w →
          Lax238815Proofs.RunsTree.Encodes P w c → M.kind c.state = .existential →
          Lax238815Proofs.RunsTree.R P (w ++ [false])) :=
      Lax238815Proofs.RunsTree.R_closed M N P
    -- paper: "By the above, every w ∈ R encodes a configuration c_w reached from the initial
    -- one after |w| steps; in particular, c_w is halting if |w| = 2^N - 1."
    have hR : ∀ w : List Bool, Lax238815Proofs.RunsTree.R P w →
        ∃ c : M.Config, Lax238815Proofs.RunsTree.Encodes P w c ∧
          M.ReachIn w.length (M.initial u) c :=
      Lax238815Proofs.RunsTree.step16 M t₁ t₂ rej hM u N hu hN P hroot huniv hexi
    -- (the clause "in particular, c_w is halting if |w| = 2^N - 1" of the same sentence)
    have hlast : ∀ (w : List Bool) (c : M.Config), M.ReachIn w.length (M.initial u) c →
        w.length = 2 ^ N - 1 → M.Halting c.state :=
      Lax238815Proofs.RunsTree.step17 M t₁ t₂ rej hM u N hu hN
    -- paper: "By induction on 2^N - 1 - |w|, every such c_w is accepting: if c_w is halting,
    -- it is not rejecting by Φ₈; otherwise, all successors of c_w (if universal), or one of
    -- them (if existential), are encoded by children of w in R, which are accepting by
    -- induction."
    have hind : ∀ (k : ℕ) (w : List Bool), 2 ^ N - 1 - w.length = k →
        Lax238815Proofs.RunsTree.R P w → ∀ c : M.Config,
        Lax238815Proofs.RunsTree.Encodes P w c → M.ReachIn w.length (M.initial u) c →
        M.Accepting c := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro w hk hw c hc hreach
        by_cases hhalt : M.Halting c.state
        · -- paper: "if c_w is halting, it is not rejecting by Φ₈"
          have hnrej : M.kind c.state ≠ .rejecting :=
            Lax238815Proofs.RunsTree.step18 M t₁ t₂ rej hM u N hu hN P h8 w c hc hreach
          exact ATM.Accepting.accepting c (hhalt.resolve_right hnrej)
        · -- paper: "otherwise, all successors of c_w (if universal), or one of them (if
          -- existential), are encoded by children of w in R, which are accepting by
          -- induction"
          -- c_w is not halting, so |w| < 2^N - 1, and the induction applies to the children
          have hlt : w.length < 2 ^ N - 1 := by
            by_contra hge
            exact hhalt (hlast w c hreach
              (le_antisymm (Nat.le_sub_one_of_lt (hN _ c hreach)) (not_lt.mp hge)))
          have hm : ∀ b : Bool, 2 ^ N - 1 - (w ++ [b]).length < k := by
            intro b
            rw [List.length_append, List.length_singleton, ← hk]
            exact Nat.sub_succ_lt_self _ _ hlt
          -- a successor of c_w is reached after |w| + 1 steps
          have hnext : ∀ (b : Bool) (c' : M.Config), M.Step c c' →
              M.ReachIn (w ++ [b]).length (M.initial u) c' := by
            intro b c' hstep
            rw [List.length_append, List.length_singleton]
            exact ATM.ReachIn.succ hreach hstep
          -- not in the paper: a non-halting state is universal or existential
          rcases Lax238815Proofs.RunsTree.kind_of_not_halting M c.state hhalt with hU | hE
          · obtain ⟨hc0, hc1⟩ := huniv w c hc hreach hU
            obtain ⟨hR0, hR1⟩ := hRuniv w c hw hc hU
            refine ATM.Accepting.universal c hU ?_
            intro c' hstep
            rcases hsucc c c' hhalt hstep with rfl | rfl
            · exact ih _ (hm false) (w ++ [false]) rfl hR0 _ hc0 (hnext false _ hstep)
            · exact ih _ (hm true) (w ++ [true]) rfl hR1 _ hc1 (hnext true _ hstep)
          · obtain ⟨c', hstep, hc'⟩ := hexi w c hc hreach hE
            have hR0 : Lax238815Proofs.RunsTree.R P (w ++ [false]) := hRexi w c hw hc hE
            exact ATM.Accepting.existential c c' hE hstep
              (ih _ (hm false) (w ++ [false]) rfl hR0 c' hc' (hnext false c' hstep))
    -- paper: "For the root, this means that M accepts u."
    obtain ⟨c₀, hc₀, hreach₀⟩ := hR [] hRroot
    have hc₀acc : M.Accepting c₀ := hind _ [] rfl hRroot c₀ hc₀ hreach₀
    -- not in the paper: the configuration reached after 0 steps is the initial one
    have hc₀eq : c₀ = M.initial u := by
      cases hreach₀
      rfl
    have hinit : M.Accepting (M.initial u) := hc₀eq ▸ hc₀acc
    exact hinit

end Lax238815Proofs
