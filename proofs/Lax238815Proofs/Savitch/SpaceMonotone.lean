import Lax238815.DecisionProblems

/-!
# Space classes are monotone in the bound

A machine that respects a space bound respects every larger bound. Hence the classes of
deterministic and of nondeterministic space of lax-434930 grow with the bound.
-/

namespace Lax238815Proofs.Savitch.SpaceMonotone

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds

/-- A machine whose work head stays below `s` on an input stays below every `s' ≥ s`. -/
theorem usesSpace_mono {M : Machine} {w : Word} {s s' : ℕ} (h : s ≤ s')
    (hM : M.UsesSpace w s) : M.UsesSpace w s' :=
  fun n c hr => (hM n c hr).trans_le h

/-- Nondeterministic space is monotone: if `s ≤ s'` pointwise, then
`NSPACE s ⊆ NSPACE s'`. -/
theorem nspace_mono {s s' : ℕ → ℕ} (h : ∀ n, s n ≤ s' n) : NSPACE s ⊆ NSPACE s' := by
  rintro A ⟨M, hd, hb⟩
  exact ⟨M, hd, fun w => usesSpace_mono (h _) (hb w)⟩

/-- Deterministic space is monotone: if `s ≤ s'` pointwise, then
`DSPACE s ⊆ DSPACE s'`. -/
theorem dspace_mono {s s' : ℕ → ℕ} (h : ∀ n, s n ≤ s' n) : DSPACE s ⊆ DSPACE s' := by
  rintro A ⟨M, hdet, hd, hb⟩
  exact ⟨M, hdet, hd, fun w => usesSpace_mono (h _) (hb w)⟩

end Lax238815Proofs.Savitch.SpaceMonotone
