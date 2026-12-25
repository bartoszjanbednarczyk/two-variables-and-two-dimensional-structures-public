import Lax238815Proofs.Alternation.SpaceInTime.StepCheck.Moves

/-!
# Correctness of the step check

The step check of `Checks` relates two configuration tracks over the input track of an input
`w` exactly when they are the encodings of a configuration of `N` and of one of its successor
configurations on `w`. In particular it relates no track that is not an encoding. In the same
sweep the equality of the two tracks is tested; its correctness is `finalRun_fst_iff` in
`Checks`.

The proof is in the files of the folder `StepCheck`. `Sequences` describes the fold of the
check by the states of its two automata after the first `k` cells. `InputHead` and `WorkHead`
say when the two automata end in a state that has seen both heads, in terms of the positions of
the marks and of the control states. `Positions` combines them into a description by positions
of the related tracks, and `Moves` matches this description with the step relation of `N`.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations

variable {N : Machine}

/-- The step check relates exactly the encodings of a configuration and of one of its
successors. -/
theorem stepRel_iff [DecidableEq N.Γ] [DecidableEq N.Q] (w : Word) (L : ℕ)
    (hL : w.length + 2 ≤ L) (A B : List (Sym N)) :
    stepRel (inputTrack w L) A B ↔
      ∃ α β : Config N w.length L, A = enc α ∧ B = enc β ∧
        N.Step w (expand α) (expand β) := by
  rw [stepRel_inputTrack_iff]
  constructor
  · rintro ⟨hA, hB, hpos⟩
    obtain ⟨α, β, rfl, rfl⟩ := exists_enc_of_stepPos w L A B hA hB _ hpos
    exact ⟨α, β, rfl, rfl,
      (stepPos_iff_step w L hL α β _ _ (getD_enc α _) (getD_enc β _)).mp hpos⟩
  · rintro ⟨α, β, rfl, rfl, h⟩
    exact ⟨length_enc α, length_enc β,
      (stepPos_iff_step w L hL α β _ _ (getD_enc α _) (getD_enc β _)).mpr h⟩

end Lax238815Proofs.Alternation.SpaceInTime
