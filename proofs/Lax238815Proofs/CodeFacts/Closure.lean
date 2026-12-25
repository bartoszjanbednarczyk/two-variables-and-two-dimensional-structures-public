import Lax238815Proofs.CodeFacts.Readability
import Lax238815Proofs.PolyTimeComputable

/-!
# Closure properties of decidable sets of formulas

Since the coding of formulas is injective, the decision problem of an intersection or of a
difference of two sets of formulas is the intersection or the difference of their decision
problems. Hence decidable sets of formulas are closed under intersection, union and
difference, and a subset of a decidable set that is cut out by a decidable test on codes is
decidable. The test may be given by the runs of a nondeterministic polynomial-time procedure
or by a reduction.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes Lax238815.Numbering
open Lax238815.PolynomialTime Lax238815Proofs.PolyTimeComputable

/-- The conjunction of two decidable predicates is decidable. -/
theorem computablePred_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
  exact ComputablePred.computable_iff.2
    ⟨fun a => f a && g a, Primrec.and.to_comp.comp hf hg, funext fun a => by simp⟩

/-- The disjunction of two decidable predicates is decidable. -/
theorem computablePred_or {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
  exact ComputablePred.computable_iff.2
    ⟨fun a => f a || g a, Primrec.or.to_comp.comp hf hg, funext fun a => by simp⟩

variable {S T F : Set (Formula ℕ ℕ)}

/-- The decision problem of the set of all formulas is the set of all codes. -/
theorem problem_univ : problem Set.univ = Set.range code := by
  ext w
  simp [problem]

/-- The decision problem of the empty set is empty. -/
theorem problem_empty : problem ∅ = ∅ := by
  ext w
  simp [problem]

/-- Every word of a decision problem is a code. -/
theorem problem_subset_range (S : Set (Formula ℕ ℕ)) : problem S ⊆ Set.range code :=
  fun _ ⟨φ, _, h⟩ => ⟨φ, h⟩

/-- A larger set of formulas has a larger decision problem. -/
theorem problem_mono (h : S ⊆ T) : problem S ⊆ problem T :=
  fun _ ⟨φ, hφ, hw⟩ => ⟨φ, h hφ, hw⟩

/-- The decision problem of a union is the union of the decision problems. -/
theorem problem_union (S T : Set (Formula ℕ ℕ)) :
    problem (S ∪ T) = problem S ∪ problem T := by
  ext w
  constructor
  · rintro ⟨φ, hφ | hφ, h⟩
    · exact Or.inl ⟨φ, hφ, h⟩
    · exact Or.inr ⟨φ, hφ, h⟩
  · rintro (⟨φ, hφ, h⟩ | ⟨φ, hφ, h⟩)
    · exact ⟨φ, Or.inl hφ, h⟩
    · exact ⟨φ, Or.inr hφ, h⟩

/-- The decision problem of an intersection is the intersection of the decision problems. -/
theorem problem_inter (S T : Set (Formula ℕ ℕ)) :
    problem (S ∩ T) = problem S ∩ problem T := by
  ext w
  constructor
  · rintro ⟨φ, ⟨hS, hT⟩, h⟩
    exact ⟨⟨φ, hS, h⟩, ⟨φ, hT, h⟩⟩
  · rintro ⟨⟨φ, hS, rfl⟩, hT⟩
    exact ⟨φ, ⟨hS, mem_problem_code.1 hT⟩, rfl⟩

/-- The decision problem of a difference is the difference of the decision problems. -/
theorem problem_diff (S T : Set (Formula ℕ ℕ)) : problem (S \ T) = problem S \ problem T := by
  ext w
  constructor
  · rintro ⟨φ, ⟨hS, hT⟩, rfl⟩
    exact ⟨⟨φ, hS, rfl⟩, fun h => hT (mem_problem_code.1 h)⟩
  · rintro ⟨⟨φ, hS, rfl⟩, hT⟩
    exact ⟨φ, ⟨hS, fun h => hT (mem_problem_code.2 h)⟩, rfl⟩

/-- The decision problem of a complement consists of the codes outside the decision
problem. -/
theorem problem_compl (S : Set (Formula ℕ ℕ)) : problem Sᶜ = Set.range code \ problem S := by
  rw [← problem_univ, ← problem_diff, Set.compl_eq_univ_sdiff]

/-- The empty set of formulas is decidable. -/
theorem decidableSet_empty : DecidableSet ∅ := by
  refine ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const false, ?_⟩
  funext w
  simp [problem_empty]

/-- The intersection of two decidable sets of formulas is decidable. -/
theorem decidableSet_inter (hS : DecidableSet S) (hT : DecidableSet T) :
    DecidableSet (S ∩ T) :=
  (computablePred_and hS hT).of_eq fun w => by rw [problem_inter]; rfl

/-- The union of two decidable sets of formulas is decidable. -/
theorem decidableSet_union (hS : DecidableSet S) (hT : DecidableSet T) :
    DecidableSet (S ∪ T) :=
  (computablePred_or hS hT).of_eq fun w => by rw [problem_union]; rfl

/-- The difference of two decidable sets of formulas is decidable: the complement of a
decidable set of formulas relative to a decidable fragment is decidable. -/
theorem decidableSet_diff (hF : DecidableSet F) (hS : DecidableSet S) :
    DecidableSet (F \ S) :=
  (computablePred_and hF hS.not).of_eq fun w => by rw [problem_diff]; rfl

/-- The set of the formulas of a decidable set that have a property is decidable if, on the
codes of the formulas of the set, the property is a decidable test. -/
theorem decidableSet_sep {Q : Formula ℕ ℕ → Prop} {P : Word → Prop} (hF : DecidableSet F)
    (hP : ComputablePred P) (h : ∀ φ ∈ F, Q φ ↔ P (code φ)) :
    DecidableSet {φ | φ ∈ F ∧ Q φ} := by
  refine (computablePred_and hF hP).of_eq fun w => ?_
  constructor
  · rintro ⟨⟨φ, hφ, rfl⟩, hw⟩
    exact ⟨φ, ⟨hφ, (h φ hφ).2 hw⟩, rfl⟩
  · rintro ⟨φ, ⟨hφ, hQ⟩, rfl⟩
    exact ⟨⟨φ, hφ, rfl⟩, (h φ hφ).1 hQ⟩

/-- If two properties agree on the formulas of a set `F`, then the formulas of `F` with the
one form a decidable set as soon as those with the other do. -/
theorem decidableSet_sep_congr {Q Q' : Formula ℕ ℕ → Prop}
    (h : DecidableSet {φ | φ ∈ F ∧ Q φ}) (hQ : ∀ φ ∈ F, Q' φ ↔ Q φ) :
    DecidableSet {φ | φ ∈ F ∧ Q' φ} := by
  have : {φ | φ ∈ F ∧ Q' φ} = {φ | φ ∈ F ∧ Q φ} :=
    Set.ext fun φ => and_congr_right fun hφ => hQ φ hφ
  rw [this]
  exact h

/-- Whether some run of a nondeterministic polynomial-time procedure outputs a word of the
decision problem of a decidable set of formulas is decidable. -/
theorem computablePred_exists_run_mem_problem (T : Procedure) (hS : DecidableSet S) :
    ComputablePred fun x : Word => ∃ y : Word, T.IsRun x y ∧ T.output x y ∈ problem S :=
  computablePred_exists_run T hS

/-- Whether all runs of a nondeterministic polynomial-time procedure output words of the
decision problem of a decidable set of formulas is decidable. -/
theorem computablePred_forall_run_mem_problem (T : Procedure) (hS : DecidableSet S) :
    ComputablePred fun x : Word => ∀ y : Word, T.IsRun x y → T.output x y ∈ problem S :=
  computablePred_forall_run T hS

/-- Whether some run of a nondeterministic polynomial-time procedure outputs the code of a
member of a decidable set of formulas is decidable. -/
theorem computablePred_exists_run_code (T : Procedure) (hS : DecidableSet S) :
    ComputablePred fun x : Word =>
      ∃ (y : Word) (ψ : Formula ℕ ℕ), T.IsRun x y ∧ T.output x y = code ψ ∧ ψ ∈ S :=
  (computablePred_exists_run_mem_problem T hS).of_eq fun x =>
    exists_congr fun y => by rw [mem_problem_iff]; simp

/-- Whether all runs of a nondeterministic polynomial-time procedure output codes of members
of a decidable set of formulas is decidable. -/
theorem computablePred_forall_run_code (T : Procedure) (hS : DecidableSet S) :
    ComputablePred fun x : Word =>
      ∀ y : Word, T.IsRun x y → ∃ ψ : Formula ℕ ℕ, T.output x y = code ψ ∧ ψ ∈ S :=
  (computablePred_forall_run_mem_problem T hS).of_eq fun x =>
    forall_congr' fun y => by rw [mem_problem_iff]

/-- Decidability pulls back along polynomial-time reductions between decision problems of
sets of formulas. -/
theorem decidableSet_of_reduces (h : Reduces (problem S) (problem T)) (hT : DecidableSet T) :
    DecidableSet S :=
  computablePred_of_reduces h hT

/-- Decidability of a language pulls back to a set of formulas along a polynomial-time
reduction of its decision problem. -/
theorem decidableSet_of_reduces_language {B : Language} (h : Reduces (problem S) B)
    (hB : ComputablePred fun w : Word => w ∈ B) : DecidableSet S :=
  computablePred_of_reduces h hB

/-- The set of the formulas of a decidable set that have a property is decidable if, for the
formulas of the set, the property holds exactly if a computable function maps the code into
the decision problem of a decidable set. -/
theorem decidableSet_sep_of_computable {Q : Formula ℕ ℕ → Prop} {f : Word → Word}
    (hF : DecidableSet F) (hT : DecidableSet T) (hf : Computable f)
    (h : ∀ φ ∈ F, Q φ ↔ f (code φ) ∈ problem T) :
    DecidableSet {φ | φ ∈ F ∧ Q φ} := by
  obtain ⟨g, hg, hgT⟩ := ComputablePred.computable_iff.1 hT
  have hP : ComputablePred fun w : Word => f w ∈ problem T :=
    ComputablePred.computable_iff.2
      ⟨fun w => g (f w), hg.comp hf, funext fun w => congrFun hgT _⟩
  exact decidableSet_sep hF hP h

/-- The set of the formulas of a decidable set that have a property is decidable if, for the
formulas of the set, the property holds exactly if a function computable in polynomial time
maps the code into the decision problem of a decidable set. -/
theorem decidableSet_sep_of_polyTime {Q : Formula ℕ ℕ → Prop} {f : Word → Word}
    (hF : DecidableSet F) (hT : DecidableSet T) (hf : PolyTime f)
    (h : ∀ φ ∈ F, Q φ ↔ f (code φ) ∈ problem T) :
    DecidableSet {φ | φ ∈ F ∧ Q φ} :=
  decidableSet_sep_of_computable hF hT (computable_of_polyTime_word hf) h

/-- The set of the formulas of a decidable set that have a property is decidable if, for the
formulas of the set, the property holds exactly if some run of a nondeterministic
polynomial-time procedure on the code outputs the code of a member of a decidable set. -/
theorem decidableSet_sep_of_exists_run {Q : Formula ℕ ℕ → Prop} (P : Procedure)
    (hF : DecidableSet F) (hT : DecidableSet T)
    (h : ∀ φ ∈ F, Q φ ↔ ∃ (y : Word) (ψ : Formula ℕ ℕ),
      P.IsRun (code φ) y ∧ P.output (code φ) y = code ψ ∧ ψ ∈ T) :
    DecidableSet {φ | φ ∈ F ∧ Q φ} :=
  decidableSet_sep hF (computablePred_exists_run_code P hT) h

/-- The set of the formulas of a decidable set that have a property is decidable if, for the
formulas of the set, the property holds exactly if all runs of a nondeterministic
polynomial-time procedure on the code output codes of members of a decidable set. -/
theorem decidableSet_sep_of_forall_run {Q : Formula ℕ ℕ → Prop} (P : Procedure)
    (hF : DecidableSet F) (hT : DecidableSet T)
    (h : ∀ φ ∈ F, Q φ ↔ ∀ y : Word, P.IsRun (code φ) y →
      ∃ ψ : Formula ℕ ℕ, P.output (code φ) y = code ψ ∧ ψ ∈ T) :
    DecidableSet {φ | φ ∈ F ∧ Q φ} :=
  decidableSet_sep hF (computablePred_forall_run_code P hT) h

end Lax238815Proofs.CodeFacts
