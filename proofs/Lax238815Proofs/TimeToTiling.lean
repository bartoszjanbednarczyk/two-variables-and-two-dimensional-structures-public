import Lax238815.TimeToTiling
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.TimeToTiling.Complete
import Lax238815Proofs.TimeToTiling.Sound
import Lax238815Proofs.TimeToTiling.Rename
import Lax434930Proofs.PolynomialComposition

/-!
# Nondeterministic exponential time reduces to bounded tiling

Every language in `NExpTime` reduces in polynomial time to a bounded tiling problem with
grids of side `2 ^ q(n)`, for a polynomial `q` with `q(n) ≥ n`. For a machine that decides
the language within `2 ^ p(n)` steps, the tiling system is the one of
`Lax238815Proofs.TimeToTiling.System`, with its colours renamed to the numbers below their
count, the polynomial is `q = p + X + 2`, and the reduction writes the input between the two
endmarkers. So the instance for an input of length `n` has length `n + 2`, and its grid has
side `2 ^ (p(n + 2) + n + 4)`. A tiling of the grid with this initial condition exists
exactly if the machine accepts the input: an accepting run gives a tiling of every grid
(`Lax238815Proofs.TimeToTiling.Complete`), and a tiling gives an accepting run, since
the instance fits in a row of the grid and the side of the grid exceeds by more than two the
number of steps of every run (`Lax238815Proofs.TimeToTiling.Sound`, `side_bounds`).
-/

namespace Lax238815Proofs.TimeToTiling

open Polynomial
open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax238815.BoundedTiling Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

/-- The side `2 ^ (p(n + 2) + (n + 2) + 2)` of the grid for inputs of length `n` exceeds the
length `n + 2` of the instance and, by more than two, the bound `2 ^ p(n)` on the number of
steps. -/
theorem side_bounds (p : Polynomial ℕ) (n : ℕ) :
    n + 2 < 2 ^ (p.eval (n + 2) + (n + 2) + 2) ∧
      2 ^ p.eval n + 2 < 2 ^ (p.eval (n + 2) + (n + 2) + 2) := by
  have h1 : 2 ^ p.eval n ≤ 2 ^ p.eval (n + 2) :=
    Nat.pow_le_pow_right (by omega)
      (Lax434930Proofs.PolynomialComposition.eval_mono p (Nat.le_add_right n 2))
  have h2 : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
  have h3 : 0 < 2 ^ p.eval (n + 2) := Nat.pos_of_ne_zero (by positivity)
  have h4 : 2 ^ (p.eval (n + 2) + (n + 2) + 2) = 2 ^ p.eval (n + 2) * 2 ^ (n + 2) * 4 := by
    rw [pow_add, pow_add]
    norm_num
  rw [h4]
  constructor
  · nlinarith
  · have h5 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    nlinarith

/-- Writing a word between the two endmarkers, with renamed letters, is computable in
polynomial time. -/
theorem polyTime_mark {k : ℕ} {Γ Q : Type} (e : Tile Γ Q ≃ Fin k) :
    PolyTime fun w : Word => (mark Γ Q w).map e := by
  have h : PolyTime fun w : Word =>
      e (.init .leftEnd) :: (w.map (fun b => e (.init (.bit b))) ++ [e (.init .rightEnd)]) :=
    polyTime_cons _ (polyTime_append_const (polyTime_map _) _)
  exact polyTime_of_eq h fun w => by simp [mark]

/--
---
conclusion: Lax238815.TimeToTiling.time_to_tiling
---
Let a machine decide the language within `2 ^ p(n)` steps. For an input of length `n`, the
side of the grid is `2 ^ (p(n + 2) + n + 4)`, and the grid has a tiling for the tiling
system of the machine, with the input between the two endmarkers as initial condition,
exactly if the machine accepts the input. The colours of the tiling system are then
numbered, which gives a tiling system over `Fin k`.
-/
theorem _root_.Lax238815Proofs.TimeToTiling (A : Language) (hA : A ∈ NEXPTIME) :
    ∃ (k : ℕ) (T : TilingSystem (Fin k)) (q : Polynomial ℕ),
      (∀ n, n ≤ q.eval n) ∧ Reduces A (BTP T fun n => 2 ^ q.eval n) := by
  obtain ⟨p, M, hdec, htime⟩ := hA
  have e : Tile M.Γ M.Q ≃ Fin (Nat.card (Tile M.Γ M.Q)) := Finite.equivFin _
  refine ⟨_, rename (system M) e, p + X + C 2, fun n => ?_, fun w => (mark M.Γ M.Q w).map e,
    polyTime_mark e, fun w => ?_⟩
  · simp only [eval_add, eval_X, eval_C]
    omega
  · obtain ⟨hlen, hsteps⟩ := side_bounds p w.length
    have hq : (p + X + C 2).eval (mark M.Γ M.Q w).length =
        p.eval (w.length + 2) + (w.length + 2) + 2 := by
      simp only [mark_length, eval_add, eval_X, eval_C]
    rw [map_mem_btp_rename, ← (hdec w).2]
    constructor
    · intro hacc
      obtain ⟨t, ht, hinit⟩ := exists_tiling hacc
      refine ⟨?_, t, ht _, hinit⟩
      change (mark M.Γ M.Q w).length < 2 ^ (p + X + C 2).eval (mark M.Γ M.Q w).length
      rw [hq, mark_length]
      exact hlen
    · rintro ⟨-, t, ht, hinit⟩
      replace ht : (system M).Tiles (2 ^ (p + X + C 2).eval (mark M.Γ M.Q w).length) t := ht
      rw [hq] at ht
      refine accepts_of_tiling ht hinit (by omega) fun n c hrun => ?_
      have : n ≤ 2 ^ p.eval w.length := htime w n c hrun
      omega

end Lax238815Proofs.TimeToTiling
