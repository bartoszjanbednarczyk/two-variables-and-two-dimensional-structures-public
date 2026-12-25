import Lax238815.UniversalRun

set_option linter.unusedVariables.analyzeTactics true

/-!
# The sentence describing runs is universal

The sentence `φ_{M,u}` of Appendix B is universal, equality-free, and uses `↓⁺` only
negatively. The paper states this without proof ("by construction"). It adds that `↓⁺`
occurs in antecedents of implications, directly or within `Next` and `Down`.
The evident argument: every quantifier of the sentence is universal and stands in a positive
position, none of its atoms is an equality, and `↓⁺` is written directly only in the
antecedent of `Φ₂` and otherwise occurs within `Next` and `Down`, which stand only in
antecedents.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.ConfigurationTree Lax238815.TreeFormula Lax238815.Machines
open Lax238815.RunFormula Lax238815.UniversalSentences

namespace UniversalRun

variable {α : Type}

/-- `Pol b φ`: the negation normal form of `φ`, if `b` is `true`, or of `¬φ`, if `b` is
`false`, has no existential quantifier and contains `↓⁺` only in negated atoms whose terms
are variables, and no atom of `φ` is an equality. We then call `φ` admissible at polarity
`b`. -/
def Pol (b : Bool) (φ : Fm α) : Prop :=
  NoExists b φ ∧ OnlyNegAt Name.desc b φ ∧ EqualityFree φ

/-- Every term over the empty set of constants is a variable. -/
theorem term_var (t : Term Empty) : ∃ v, t = Term.var v := by
  cases t with
  | var v => exact ⟨v, rfl⟩
  | const c => exact c.elim

/-- `⊤` is admissible at both polarities. -/
theorem pol_verum (b : Bool) : Pol b (Formula.verum : Fm α) :=
  ⟨by simp [NoExists], by simp [OnlyNegAt], fun _ _ h => h⟩

/-- `¬φ` is admissible at polarity `b` if `φ` is admissible at the opposite polarity. -/
theorem pol_neg {b : Bool} {φ : Fm α} (h : Pol (!b) φ) : Pol b (.neg φ) :=
  ⟨by simpa [NoExists] using h.1, by simpa [OnlyNegAt] using h.2.1, h.2.2⟩

/-- A conjunction is admissible at polarity `b` if both of its conjuncts are. -/
theorem pol_and {b : Bool} {φ ψ : Fm α} (h₁ : Pol b φ) (h₂ : Pol b ψ) : Pol b (.and φ ψ) :=
  ⟨by simpa [NoExists] using ⟨h₁.1, h₂.1⟩, by simpa [OnlyNegAt] using ⟨h₁.2.1, h₂.2.1⟩,
    fun s t h => h.elim (h₁.2.2 s t) (h₂.2.2 s t)⟩

/-- A disjunction is admissible at polarity `b` if both of its disjuncts are. -/
theorem pol_or {b : Bool} {φ ψ : Fm α} (h₁ : Pol b φ) (h₂ : Pol b ψ) : Pol b (.or φ ψ) :=
  ⟨by simpa [NoExists] using ⟨h₁.1, h₂.1⟩, by simpa [OnlyNegAt] using ⟨h₁.2.1, h₂.2.1⟩,
    fun s t h => h.elim (h₁.2.2 s t) (h₂.2.2 s t)⟩

/-- An implication has its antecedent at the opposite polarity. -/
theorem pol_imp {b : Bool} {φ ψ : Fm α} (h₁ : Pol (!b) φ) (h₂ : Pol b ψ) :
    Pol b (Formula.imp φ ψ) :=
  pol_or (pol_neg h₁) h₂

/-- A biconditional is admissible at polarity `b` if both sides are admissible at both
polarities. -/
theorem pol_iff {b : Bool} {φ ψ : Fm α} (h₁ : ∀ b, Pol b φ) (h₂ : ∀ b, Pol b ψ) :
    Pol b (Formula.iff φ ψ) :=
  pol_and (pol_imp (h₁ _) (h₂ _)) (pol_imp (h₂ _) (h₁ _))

/-- A big conjunction is admissible at polarity `b` if all its members are. -/
theorem pol_bigAnd {b : Bool} {l : List (Fm α)} (h : ∀ φ ∈ l, Pol b φ) :
    Pol b (Formula.bigAnd l) := by
  induction l with
  | nil => exact pol_verum b
  | cons φ l ih =>
    exact pol_and (h φ (List.mem_cons_self ..))
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- A big disjunction is admissible at polarity `b` if all its members are. -/
theorem pol_bigOr {b : Bool} {l : List (Fm α)} (h : ∀ φ ∈ l, Pol b φ) :
    Pol b (Formula.bigOr l) := by
  induction l with
  | nil => exact pol_neg (pol_verum _)
  | cons φ l ih =>
    exact pol_or (h φ (List.mem_cons_self ..))
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- `∀v φ` is admissible at polarity `true` if `φ` is. -/
theorem pol_all {v : Var} {φ : Fm α} (h : Pol true φ) : Pol true (.all v φ) :=
  ⟨by simpa [NoExists] using h.1, by simpa [OnlyNegAt] using h.2.1, h.2.2⟩

/-- An atom of a predicate other than `↓⁺` is admissible at both polarities. -/
theorem pol_unary {P : Name α} (hP : P ≠ .desc) (b : Bool) (t : Term Empty) :
    Pol b (unary P t) := by
  refine ⟨by simp [unary, Formula.rel, NoExists], ?_, ?_⟩
  · simp only [unary, Formula.rel, OnlyNegAt]
    exact fun h => absurd h hP
  · intro s t' h
    simp [unary, Formula.rel, Formula.atoms] at h

/-- The atom `s ↓⁺ t` is admissible at polarity `false`. -/
theorem pol_desc (s t : Term Empty) : Pol false (desc s t : Fm α) := by
  refine ⟨by simp [desc, Formula.rel, NoExists], ?_, ?_⟩
  · simp only [desc, Formula.rel, OnlyNegAt]
    exact fun _ => ⟨trivial, fun t' _ => term_var t'⟩
  · intro s' t' h
    simp [desc, Formula.rel, Formula.atoms] at h

/-- The literal `Bᵢ(t)` or `¬Bᵢ(t)`, for predicates `Bᵢ` other than `↓⁺`, is admissible at both
polarities. -/
theorem pol_bitLit {B : ℕ → Name α} (hB : ∀ i, B i ≠ .desc) (b : Bool) (i : ℕ) (c : Bool)
    (t : Term Empty) : Pol b (bitLit B i c t) := by
  unfold bitLit
  split
  · exact pol_unary (hB i) b t
  · exact pol_neg (pol_unary (hB i) _ t)

/-- `B(t) = ℓ`, for predicates `Bᵢ` other than `↓⁺`, is admissible at both polarities. -/
theorem pol_valEq {B : ℕ → Name α} (hB : ∀ i, B i ≠ .desc) (b : Bool) (N ℓ : ℕ)
    (t : Term Empty) : Pol b (valEq N B ℓ t) := by
  refine pol_bigAnd fun φ hφ => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
  exact pol_bitLit hB b i _ t

/-- `B(t) ≥ ℓ`, for predicates `Bᵢ` other than `↓⁺`, is admissible at both polarities. -/
theorem pol_valGe {B : ℕ → Name α} (hB : ∀ i, B i ≠ .desc) (b : Bool) (N ℓ : ℕ)
    (t : Term Empty) : Pol b (valGe N B ℓ t) := by
  refine pol_or (pol_valEq hB b N ℓ t) (pol_bigOr fun φ hφ => ?_)
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
  refine pol_and (pol_unary (hB i) b t) (pol_bigAnd fun ψ hψ => ?_)
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hψ
  exact pol_bitLit hB b j _ t

/-- `B(s) = B(t)`, for predicates `Bᵢ` other than `↓⁺`, is admissible at both polarities. -/
theorem pol_valSame {B : ℕ → Name α} (hB : ∀ i, B i ≠ .desc) (b : Bool) (N : ℕ)
    (s t : Term Empty) : Pol b (valSame N B s t) := by
  refine pol_bigAnd fun φ hφ => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
  exact pol_iff (fun b => pol_unary (hB i) b s) (fun b => pol_unary (hB i) b t)

/-- `B(t) = B(s) + 1`, for predicates `Bᵢ` other than `↓⁺`, is admissible at both polarities. -/
theorem pol_valSucc {B : ℕ → Name α} (hB : ∀ i, B i ≠ .desc) (b : Bool) (N : ℕ)
    (s t : Term Empty) : Pol b (valSucc N B s t) := by
  refine pol_bigOr fun φ hφ => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
  refine pol_and (pol_and (pol_and (pol_neg (pol_unary (hB i) _ s)) (pol_unary (hB i) b t))
    (pol_bigAnd fun ψ hψ => ?_)) (pol_bigAnd fun ψ hψ => ?_)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hψ
    exact pol_and (pol_unary (hB j) b s) (pol_neg (pol_unary (hB j) _ t))
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hψ
    exact pol_iff (fun b => pol_unary (hB j) b s) (fun b => pol_unary (hB j) b t)

/-- The predicate `Dᵢ` is not `↓⁺`. -/
theorem D_ne_desc (i : ℕ) : (Name.D i : Name α) ≠ .desc := fun h => by cases h

/-- The predicate `Cᵢ` is not `↓⁺`. -/
theorem C_ne_desc (i : ℕ) : (Name.C i : Name α) ≠ .desc := fun h => by cases h

variable {M : ATM}

/-- The atom `A_a(t)` is admissible at both polarities. -/
theorem pol_letter (b : Bool) (a : M.Letter) (t : Term Empty) : Pol b (letter a t) :=
  pol_unary (fun h => by cases h) b t

/-- The atom `Q_q(t)` is admissible at both polarities. -/
theorem pol_state (b : Bool) (q : M.State) (t : Term Empty) : Pol b (state q t) :=
  pol_unary (fun h => by cases h) b t

/-- The atom `H(t)` is admissible at both polarities. -/
theorem pol_head (b : Bool) (t : Term Empty) : Pol b (head t : Fm (Aux M)) :=
  pol_unary (fun h => by cases h) b t

/-- The atom `L(t)` is admissible at both polarities. -/
theorem pol_L (b : Bool) (t : Term Empty) : Pol b (unary .L t : Fm α) :=
  pol_unary (fun h => by cases h) b t

/-- `Next(s, t)` is admissible at polarity `false`, that is, in an antecedent. -/
theorem pol_next (N : ℕ) (s t : Term Empty) : Pol false (next N s t : Fm α) :=
  pol_and (pol_and (pol_desc s t) (pol_valSame D_ne_desc _ N s t))
    (pol_valSucc C_ne_desc _ N s t)

/-- `Down(s, t)` is admissible at polarity `false`, that is, in an antecedent. -/
theorem pol_down (N : ℕ) (s t : Term Empty) : Pol false (down N s t : Fm α) :=
  pol_and (pol_and (pol_desc s t) (pol_valSucc D_ne_desc _ N s t))
    (pol_valSame C_ne_desc _ N t s)

/-- `Φ₁` is admissible at polarity `true`. -/
theorem pol_phi1 (M : ATM) : Pol true (phi1 M) := by
  refine pol_all (pol_bigOr fun φ hφ => ?_)
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hφ
  refine pol_and (pol_letter _ a _) (pol_bigAnd fun ψ hψ => ?_)
  obtain ⟨a', _, rfl⟩ := List.mem_map.1 hψ
  exact pol_neg (pol_letter _ a' _)

/-- `Φ₂` is admissible at polarity `true`. -/
theorem pol_phi2 (M : ATM) (N : ℕ) : Pol true (phi2 M N) :=
  pol_all (pol_all (pol_imp (pol_and (pol_desc _ _) (pol_valSame D_ne_desc _ N _ _))
    (pol_neg (pol_and (pol_head _ _) (pol_head _ _)))))

/-- `Φ₃` is admissible at polarity `true`. -/
theorem pol_phi3 (M : ATM) : Pol true (phi3 M) := by
  refine pol_all (pol_and (pol_iff (fun b => pol_head b _) fun b => pol_bigOr fun φ hφ => ?_)
    (pol_bigAnd fun φ hφ => ?_))
  · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hφ
    exact pol_state b q _
  · obtain ⟨q, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 hφ
    exact pol_neg (pol_and (pol_state _ q _) (pol_state _ q' _))

/-- `Φ₄` is admissible at polarity `true`. -/
theorem pol_phi4 (M : ATM) (N : ℕ) : Pol true (phi4 M N) :=
  pol_all (pol_imp (pol_and (pol_valEq D_ne_desc _ N 0 _) (pol_valEq C_ne_desc _ N 0 _))
    (pol_and (pol_head _ _) (pol_state _ _ _)))

/-- `Φ₅` is admissible at polarity `true`. -/
theorem pol_phi5 (M : ATM) (u : List M.Letter) (N : ℕ) : Pol true (phi5 M u N) := by
  refine pol_bigAnd fun φ hφ => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
  exact pol_all (pol_imp (pol_and (pol_valEq D_ne_desc _ N 0 _)
    (pol_valEq C_ne_desc _ N i.val _)) (pol_letter _ _ _))

/-- `Φ₆` is admissible at polarity `true`. -/
theorem pol_phi6 (M : ATM) (u : List M.Letter) (N : ℕ) : Pol true (phi6 M u N) :=
  pol_all (pol_imp (pol_and (pol_valEq D_ne_desc _ N 0 _)
    (pol_valGe C_ne_desc _ N u.length _)) (pol_letter _ _ _))

/-- `Φ₇` is admissible at polarity `true`. -/
theorem pol_phi7 (M : ATM) (N : ℕ) : Pol true (phi7 M N) := by
  refine pol_all (pol_all (pol_imp (pol_and (pol_down N _ _) (pol_neg (pol_head _ _)))
    (pol_bigAnd fun φ hφ => ?_)))
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hφ
  exact pol_iff (fun b => pol_letter b a _) (fun b => pol_letter b a _)

/-- `Φ₈` is admissible at polarity `true`. -/
theorem pol_phi8 (M : ATM) (rej : M.State) : Pol true (phi8 M rej) :=
  pol_all (pol_neg (pol_state _ rej _))

/-- `ψ_t` is admissible at polarity `true`. -/
theorem pol_psi (N : ℕ) (t : M.Transition) : Pol true (psi N t) := by
  obtain ⟨q', a', d⟩ := t
  cases d
  · exact pol_and (pol_and (pol_letter _ a' _) (pol_neg (pol_valEq C_ne_desc _ N _ _)))
      (pol_all (pol_imp (pol_next N _ _) (pol_and (pol_head _ _) (pol_state _ q' _))))
  · exact pol_and (pol_and (pol_letter _ a' _) (pol_neg (pol_valEq C_ne_desc _ N _ _)))
      (pol_all (pol_imp (pol_next N _ _) (pol_and (pol_head _ _) (pol_state _ q' _))))

/-- `A_a(x) ∧ Q_q(x) ∧ H(x) ∧ Down(x, y)` is admissible at polarity `false`. -/
theorem pol_scans (N : ℕ) (q : M.State) (a : M.Letter) : Pol false (scans N q a) :=
  pol_and (pol_and (pol_and (pol_letter _ a _) (pol_state _ q _)) (pol_head _ _))
    (pol_down N _ _)

/-- `Φ^∃_{q,a}` is admissible at polarity `true`. -/
theorem pol_phiEx (N : ℕ) (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    Pol true (phiEx N q a t₁ t₂) :=
  pol_all (pol_all (pol_imp (pol_and (pol_scans N q a) (pol_L _ _))
    (pol_or (pol_psi N t₁) (pol_psi N t₂))))

/-- `Φ^∀_{q,a}` is admissible at polarity `true`. -/
theorem pol_phiAll (N : ℕ) (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    Pol true (phiAll N q a t₁ t₂) :=
  pol_all (pol_all (pol_imp (pol_scans N q a)
    (pol_and (pol_imp (pol_L _ _) (pol_psi N t₁))
      (pol_imp (pol_neg (pol_L _ _)) (pol_psi N t₂)))))

/-- The sentence `φ_{M,u}` is admissible at polarity `true`. -/
theorem pol_phiRun (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (u : List M.Letter) (N : ℕ) : Pol true (phiRun M t₁ t₂ rej u N) := by
  refine pol_and (pol_and (pol_bigAnd fun φ hφ => ?_) (pol_bigAnd fun φ hφ => ?_))
    (pol_bigAnd fun φ hφ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pol_phi1 M
    · exact pol_phi2 M N
    · exact pol_phi3 M
    · exact pol_phi4 M N
    · exact pol_phi5 M u N
    · exact pol_phi6 M u N
    · exact pol_phi7 M N
    · exact pol_phi8 M rej
  · obtain ⟨q, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hφ
    exact pol_phiEx N q a _ _
  · obtain ⟨q, _, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hφ
    exact pol_phiAll N q a _ _

end UniversalRun

/-- Paper: "By construction, φ_{M,u} is universal, equality-free, and uses ↓⁺ only negatively,
namely in antecedents of implications, directly or within Next and Down."

Paper uses: none -/
theorem UniversalRun.step1 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (u : List M.Letter) (N : ℕ) :
    Universal (phiRun M t₁ t₂ rej u N) ∧ EqualityFree (phiRun M t₁ t₂ rej u N) ∧
      OnlyNegatively .desc (phiRun M t₁ t₂ rej u N) := by
  obtain ⟨h₁, h₂, h₃⟩ := UniversalRun.pol_phiRun M t₁ t₂ rej u N
  exact ⟨h₁, h₃, h₂⟩

/--
---
conclusion: Lax238815.UniversalRun.universal_run
---
The paper states this without proof ("by construction").
The evident argument: the three properties are read off the definition of `φ_{M,u}`,
conjunct by conjunct.
-/
theorem UniversalRun (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (u : List M.Letter) (N : ℕ) :
    Universal (phiRun M t₁ t₂ rej u N) ∧ EqualityFree (phiRun M t₁ t₂ rej u N) ∧
      OnlyNegatively .desc (phiRun M t₁ t₂ rej u N) := by
  -- paper: "By construction, φ_{M,u} is universal, equality-free, and uses ↓⁺ only
  -- negatively, namely in antecedents of implications, directly or within Next and Down."
  have h : Universal (phiRun M t₁ t₂ rej u N) ∧ EqualityFree (phiRun M t₁ t₂ rej u N) ∧
      OnlyNegatively .desc (phiRun M t₁ t₂ rej u N) :=
    Lax238815Proofs.UniversalRun.step1 M t₁ t₂ rej u N
  exact h

end Lax238815Proofs
