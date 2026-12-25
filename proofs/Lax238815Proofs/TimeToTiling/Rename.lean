import Lax238815.BoundedTiling
import Mathlib.Logic.Equiv.Defs

/-!
# Renaming the colours of a tiling system

A bijection between two sets of colours carries a tiling system over the first set to a
tiling system over the second, and the bounded tiling problems of the two systems correspond
under the letter-to-letter map of words.
-/

namespace Lax238815Proofs.TimeToTiling

open Lax238815.BoundedTiling

variable {C D : Type}

/-- The tiling system `T` with its colours renamed along `e`. -/
def rename (T : TilingSystem C) (e : C ≃ D) : TilingSystem D :=
  ⟨fun a b => T.H (e.symm a) (e.symm b), fun a b => T.V (e.symm a) (e.symm b)⟩

/-- A word is a yes-instance of a bounded tiling problem exactly if the renamed word is a
yes-instance of the problem of the renamed system. -/
theorem map_mem_btp_rename (T : TilingSystem C) (e : C ≃ D) (f : ℕ → ℕ) (c : List C) :
    c.map e ∈ BTP (rename T e) f ↔ c ∈ BTP T f := by
  constructor
  · rintro ⟨hlen, t, ⟨hH, hV⟩, hinit⟩
    rw [List.length_map] at hlen hH hV
    refine ⟨hlen, fun i j => e.symm (t i j), ⟨hH, hV⟩, fun i hi => ?_⟩
    change e.symm (t i 0) = c[i]
    rw [hinit i (by simpa using hi), List.getElem_map, Equiv.symm_apply_apply]
  · rintro ⟨hlen, t, ⟨hH, hV⟩, hinit⟩
    refine ⟨by simpa using hlen, fun i j => e (t i j), ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩,
      fun i hi => ?_⟩
    · rw [List.length_map] at hi hj
      change T.H (e.symm (e (t i j))) (e.symm (e (t (i + 1) j)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hH i j hi hj
    · rw [List.length_map] at hi hj
      change T.V (e.symm (e (t i j))) (e.symm (e (t i (j + 1))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hV i j hi hj
    · change e (t i 0) = (c.map e)[i]
      rw [List.getElem_map, hinit i (by simpa using hi)]

end Lax238815Proofs.TimeToTiling
