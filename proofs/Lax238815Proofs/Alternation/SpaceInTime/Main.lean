import Lax238815.AlternatingTime
import Lax238815Proofs.Alternation.SpaceInTime.Start
import Lax238815Proofs.Alternation.SpaceInTime.Layout
import Lax238815Proofs.Alternation.SpaceInTime.Init
import Lax238815Proofs.Alternation.SpaceInTime.Midpoint
import Lax238815Proofs.Alternation.SpaceInTime.Reachability
import Lax238815Proofs.Alternation.SpaceInTime.TermCheck

/-!
# Nondeterministic exponential space is contained in alternating exponential time

This file assembles the simulation of a space-bounded machine `N` by an alternating Turing
machine with a single tape (Chandra, Kozen and Stockmeyer, *Alternation*, Theorem 3.1, for
space bounds that the machine lays out itself).

* `core_acc_iff`, `core_within`: on a laid-out region of `L` cells, the part of the program
  after the layout accepts exactly when `N` accepts within `L` work cells, and it takes at most
  `coreBound p L` steps. These two statements do not depend on how the region was laid out.
* `accepts_mem_aexptime`: if `N` uses at most `(n + 2) · 2 ^ (c · (n + 2) ^ d)` work cells,
  then the language accepted by `N` is in `AEXPTIME`.
* `nspace_subset_aexptime`: the same statement for the class of languages decided within
  such a bound.
* `nexpspace_subset_aexptime`, `expspace_subset_aexptime`: the inclusions of the classes.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime Lax434930.SpaceBounds
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations
open Lax238815.Machines Lax238815.AlternatingTime Lax238815.DecisionProblems

variable {p : Params}

/-- On the laid-out region of `L` cells for the input `w`, the program accepts from the
initialisation node exactly when `N` accepts `w`, provided that `N` stays within `L` work cells
on `w` and the counter can count the configurations with `L` work cells. -/
theorem core_acc_iff (w : Word) (L : ℕ) (hL : w.length + 2 ≤ L) (hs : p.N.UsesSpace w L)
    (hc : Fintype.card (Config p.N w.length L) ≤ 2 ^ (p.digit * L)) :
    (prog p).Acc Node.initA (laidOut p w L) ↔ p.N.Accepts w := by
  have hL0 : 0 < L := by omega
  have hx : (laidOut p w L).length = L := length_laidOut w L hL
  have hI : inpT (initRegion (laidOut p w L)) = inputTrack w L := by
    rw [inpT_initRegion, inpT_laidOut w L hL]
  have hA : aT (initRegion (laidOut p w L)) = enc (initConfig p.N w.length L hL0) := by
    rw [aT_initRegion, hx, initTrack_eq_enc]
  have hC : ctrSum (initRegion (laidOut p w L)) = p.digit * L := by
    rw [ctrSum_initRegion, hx]
  rw [(initA_detStep _).acc_iff, guessB_acc_iff,
    accepts_iff_within p.N w L (p.digit * L) hL0 hs hc]
  constructor
  · rintro ⟨B, hB, hacc⟩
    rw [checkB_acc_iff, dec_acc_iff, inpT_setB _ _ hB, bT_setB _ _ hB, aT_setB _ _ hB,
      ctrSum_setB _ _ hB, hI, hA, hC] at hacc
    obtain ⟨hterm, hw⟩ := hacc
    obtain ⟨β, rfl, ht, ha⟩ := (termOK_iff w L hL B).mp hterm
    exact ⟨β, ht, ha, (within_enc_iff w L hL _ _ _).mp hw⟩
  · rintro ⟨β, ht, ha, hw⟩
    have hB : (enc β).length = (initRegion (laidOut p w L)).length := by simp [hx]
    refine ⟨enc β, hB, ?_⟩
    rw [checkB_acc_iff, dec_acc_iff, inpT_setB _ _ hB, bT_setB _ _ hB, aT_setB _ _ hB,
      ctrSum_setB _ _ hB, hI, hA, hC]
    exact ⟨(termOK_iff w L hL _).mpr ⟨β, rfl, ht, ha⟩, (within_enc_iff w L hL _ _ _).mpr hw⟩

/-- From the initialisation node, on any region of `L` cells, every computation path has at
most `coreBound p L` steps. -/
theorem core_within (x : List (Cell p)) :
    (prog p).Within (coreBound p x.length) Node.initA x := by
  have h3 : ∀ B : List (Sym p.N), B.length = (initRegion x).length →
      (prog p).Within ((4 * (p.digit * x.length) + 2) * (2 * x.length + 5)) Node.dec
        (setB (initRegion x) B) := by
    intro B hB
    have h := dec_within (setB (initRegion x) B)
    rwa [ctrSum_setB _ _ hB, ctrSum_initRegion, length_setB _ _ hB, length_initRegion] at h
  have h2 := guessB_within (initRegion x) _ fun B hB =>
    (checkB_within _ _ (h3 B hB)).mono (le_of_eq (by rw [length_setB _ _ hB]))
  have h1 := (initA_detStep x).within h2
  refine h1.mono ?_
  simp only [length_initRegion, coreBound]
  exact le_of_eq (by ring)

/-- On every region the program is bounded by `2 ^ (m ^ k)` for the number `m` of cells of
the region and the exponent `k = clockExp p`. -/
theorem start_within (x : List (Cell p)) :
    (prog p).Within (2 ^ (x.length ^ clockExp p)) Node.start x := by
  by_cases hx : ∃ w : Word, x = w.map (Cell.bit p) ∧ 2 ≤ w.length
  · obtain ⟨w, rfl, hw⟩ := hx
    obtain ⟨t, ht, hr⟩ := layout_detReach (p := p) w
    have h := (start_detStep (p := p) w hw).within (hr.within (core_within _))
    refine h.mono ?_
    rw [length_laidOut w _ (le_regionLength p w.length), List.length_map]
    have := clock_le p w.length hw
    omega
  · refine (start_within_short x ?_).mono (succ_le_two_pow_pow _ _ (one_le_clockExp p))
    by_contra hcon
    simp only [not_or, not_lt, not_forall, not_not] at hcon
    obtain ⟨hlen, w, rfl⟩ := hcon
    exact hx ⟨w, rfl, by simpa using hlen⟩

/-- The program accepts the bit cells of an input `w` exactly when `N` accepts `w`, if the
table is right for the inputs of length at most one, `N` stays within the laid-out region on
longer inputs, and the counter can count the configurations. -/
theorem start_acc_iff (w : Word)
    (hshort : w.length < 2 → (p.short w = true ↔ p.N.Accepts w))
    (hs : 2 ≤ w.length → p.N.UsesSpace w (regionLength p w.length))
    (hc : Fintype.card (Config p.N w.length (regionLength p w.length)) ≤
      2 ^ (p.digit * regionLength p w.length)) :
    (prog p).Acc Node.start (w.map (Cell.bit p)) ↔ p.N.Accepts w := by
  rcases Nat.lt_or_ge w.length 2 with hw | hw
  · rw [start_acc_short w hw, hshort hw]
  · obtain ⟨t, -, hr⟩ := layout_detReach (p := p) w
    rw [(start_detStep (p := p) w hw).acc_iff, hr.acc_iff,
      core_acc_iff w _ (le_regionLength p w.length) (hs hw) hc]

/-- The parameters of the simulation of `N` for the language `A`, with `c` repetitions and
nesting depth `d` of the layout routine. -/
noncomputable def paramsOf (N : Machine) (A : Language) (c d : ℕ) : Params where
  N := N
  decΓ := Classical.decEq _
  decQ := Classical.decEq _
  syms := Finset.univ.toList
  mem_syms := fun s => by simp
  short := fun w => @decide (w ∈ A) (Classical.dec _)
  digit := Fintype.card N.Q + Fintype.card N.Γ + 2
  reps := c
  deg := d

/-- If a machine uses at most `(n + 2) · 2 ^ (c · (n + 2) ^ d)` work cells on the inputs of
length `n`, then the language that it accepts is in `AEXPTIME`. -/
theorem accepts_mem_aexptime (N : Machine) (A : Language) (c d : ℕ)
    (hA : ∀ w : Word, N.Accepts w ↔ w ∈ A)
    (hs : ∀ w : Word, N.UsesSpace w ((w.length + 2) * 2 ^ (c * (w.length + 2) ^ d))) :
    A ∈ AEXPTIME := by
  let p := paramsOf N A c d
  refine ⟨(prog p).toATM,
    ⟨fun v => (prog p).letter (Cell.bit p v),
      fun v v' h => Cell.bit_injective p ((prog p).toSweeper.cellLetter_injective h)⟩,
    clockExp p, one_le_clockExp p, fun v => (prog p).toSweeper.cellLetter_ne_blank _, ?_, ?_⟩
  · exact (prog p).toATM_worksInTime _ (monotone_two_pow_pow _) fun x => start_within x
  · intro w
    have hmap : w.map (fun v => (prog p).letter (Cell.bit p v)) =
        (w.map (Cell.bit p)).map (prog p).letter := by
      rw [List.map_map]
      rfl
    change w ∈ A ↔ (prog p).toATM.Accepts (w.map fun v => (prog p).letter (Cell.bit p v))
    rw [hmap, (prog p).toATM_accepts_map_iff, ← hA w]
    refine (start_acc_iff (p := p) w (fun _ => ?_) (fun _ => hs w) ?_).symm
    · exact (@decide_eq_true_iff _ (Classical.dec _)).trans (hA w).symm
    · exact card_config_le N w.length _ (le_regionLength p w.length)

/-- Nondeterministic space `(n + 2) · 2 ^ (c · (n + 2) ^ d)` is contained in alternating
exponential time. -/
theorem nspace_subset_aexptime (c d : ℕ) :
    NSPACE (fun n => (n + 2) * 2 ^ (c * (n + 2) ^ d)) ⊆ AEXPTIME := by
  rintro A ⟨N, hN, hs⟩
  exact accepts_mem_aexptime N A c d (fun w => (hN w).2) hs

end Lax238815Proofs.Alternation.SpaceInTime

namespace Lax238815Proofs.Alternation

open Lax434930.SpaceBounds Lax238815.AlternatingTime Lax238815.DecisionProblems
open Lax238815Proofs.Alternation.SpaceInTime

/-- Nondeterministic exponential space is contained in alternating exponential time. -/
theorem nexpspace_subset_aexptime : NEXPSPACE ⊆ AEXPTIME := by
  rintro A ⟨q, N, hN, hs⟩
  exact accepts_mem_aexptime N A (q.eval 1) q.natDegree (fun w => (hN w).2)
    fun w => usesSpace_mono (hs w) (two_pow_eval_le q w.length)

/-- Deterministic exponential space is contained in alternating exponential time. -/
theorem expspace_subset_aexptime : EXPSPACE ⊆ AEXPTIME := by
  rintro A ⟨q, N, -, hN, hs⟩
  exact nexpspace_subset_aexptime ⟨q, N, hN, hs⟩

end Lax238815Proofs.Alternation
