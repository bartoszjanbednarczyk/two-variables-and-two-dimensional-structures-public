import Lax238815Proofs.Alternation.SpaceInTime.StepCheck
import Lax434930Proofs.SavitchProofs.Configurations
import Lax434930Proofs.SavitchProofs.ShortPaths

/-!
# Acceptance of the space-bounded machine as bounded reachability

If the work head of `N` stays within the first `L` work cells on the input `w`, then `N`
accepts `w` exactly when some terminal accepting configuration is reachable from the initial
configuration by a walk in the graph of configurations with `L` work cells; such a walk may be
taken to be no longer than the number of these configurations. Walks between configurations
correspond to walks between their encodings in the step relation of the step check.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations
open Lax434930Proofs.SavitchDefinitions.ConfigurationGraph

variable {N : Machine}

/-- The step relation of `N` on the input `w` between configurations with `L` work cells. -/
def cfgStep (N : Machine) (w : Word) (L : ℕ) (α β : Config N w.length L) : Prop :=
  N.Step w (expand α) (expand β)

/-- A machine that stays within `s` work cells stays within any larger number of cells. -/
theorem usesSpace_mono {w : Word} {s s' : ℕ} (h : N.UsesSpace w s) (hs : s ≤ s') :
    N.UsesSpace w s' :=
  fun n c hr => (h n c hr).trans_le hs

/-- A configuration with `L` work cells is determined by the configuration it stands for. -/
theorem expand_injective {n L : ℕ} : Function.Injective (expand : Config N n L → N.Config) := by
  intro α β h
  have h1 : α.state = β.state := congrArg (·.state) h
  have h2 : α.inputHead = β.inputHead := Fin.ext (congrArg (·.inputHead) h)
  have h3 : α.workHead = β.workHead := Fin.ext (congrArg (·.workHead) h)
  have h4 : α.tape = β.tape := by
    funext j
    have := congrFun (congrArg (·.tape) h) j.val
    simpa [expand] using this
  cases α
  cases β
  simp_all

/-- A walk in the graph on the numbers of the configurations is a walk between the
configurations. -/
theorem walk_cfgStep_iff (w : Word) (L k : ℕ) (α β : Config N w.length L) :
    Reachability.Walk (fun u v => graph N w L u v = true) k (numbering N w.length L α)
      (numbering N w.length L β) ↔ Reachability.Walk (cfgStep N w L) k α β := by
  have key : ∀ j x y, Reachability.Walk (fun u v => graph N w L u v = true) j x y →
      Reachability.Walk (cfgStep N w L) j ((numbering N w.length L).symm x)
        ((numbering N w.length L).symm y) := by
    intro j x y h
    induction h with
    | nil => exact .nil _
    | @tail _ _ b c _ e ih =>
      refine .tail ih ?_
      exact (Lax434930Proofs.SavitchProofs.graph_edge N w L
        ((numbering N w.length L).symm b) ((numbering N w.length L).symm c)).mp
        (by simpa using e)
  constructor
  · intro h
    simpa using key _ _ _ h
  · intro h
    induction h with
    | nil => exact .nil _
    | tail _ e ih =>
      exact .tail ih ((Lax434930Proofs.SavitchProofs.graph_edge N w L _ _).mpr e)

/-- The machine accepts exactly when a terminal accepting configuration is reachable from the
initial configuration by a walk of length at most `2 ^ i` among the configurations with `L`
work cells, provided that there are at most `2 ^ i` such configurations. -/
theorem accepts_iff_within (N : Machine) (w : Word) (L i : ℕ) (hL : 0 < L)
    (hs : N.UsesSpace w L) (hi : Fintype.card (Config N w.length L) ≤ 2 ^ i) :
    N.Accepts w ↔
      ∃ β : Config N w.length L, N.Terminal w (expand β) ∧ N.accept β.state = true ∧
        Reachability.Within (cfgStep N w L) (2 ^ i) (initConfig N w.length L hL) β := by
  rw [← Lax434930Proofs.SavitchProofs.configuration_acceptance N w L hs]
  constructor
  · rintro ⟨a, b, ha, hb, hacc, hreach⟩
    obtain rfl : a = initConfig N w.length L hL :=
      expand_injective (ha.trans (expand_initConfig _ _ hL).symm)
    obtain ⟨k, hk, hwalk⟩ := (Lax434930Proofs.SavitchProofs.short_paths _ _ _).mp hreach
    exact ⟨b, hb, hacc, k, hk.le.trans hi, (walk_cfgStep_iff w L k _ _).mp hwalk⟩
  · rintro ⟨β, hb, hacc, k, -, hwalk⟩
    exact ⟨initConfig N w.length L hL, β, expand_initConfig _ _ hL, hb, hacc,
      Lax434930Proofs.SavitchProofs.walk_reachable ((walk_cfgStep_iff w L k _ _).mpr hwalk)⟩

/-- Walks along an injective map: if the relation `R'` holds between two images exactly when
`R` holds between the originals, and holds only between images, then walks of `R'` from an image
are the images of the walks of `R`. -/
theorem within_map_iff {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} {f : α → β}
    (hf : Function.Injective f)
    (hR : ∀ x y : β, R' x y ↔ ∃ a b, x = f a ∧ y = f b ∧ R a b) (k : ℕ) (a b : α) :
    Reachability.Within R' k (f a) (f b) ↔ Reachability.Within R k a b := by
  have hbwd : ∀ (j : ℕ) (b' : α), Reachability.Walk R j a b' →
      Reachability.Walk R' j (f a) (f b') := by
    intro j b' h
    induction h with
    | nil => exact .nil _
    | tail _ e ih => exact .tail ih ((hR _ _).mpr ⟨_, _, rfl, rfl, e⟩)
  have hfwd : ∀ (j : ℕ) (y : β), Reachability.Walk R' j (f a) y →
      ∃ b', y = f b' ∧ Reachability.Walk R j a b' := by
    intro j y h
    generalize hx : f a = x at h
    induction h with
    | nil => exact ⟨a, hx.symm, .nil a⟩
    | tail _ e ih =>
      obtain ⟨m, rfl, hm⟩ := ih hx
      obtain ⟨a', b', ha', rfl, hab⟩ := (hR _ _).mp e
      obtain rfl := hf ha'
      exact ⟨b', rfl, .tail hm hab⟩
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨b', hb', hw⟩ := hfwd j _ h
    obtain rfl := hf hb'
    exact ⟨j, hj, hw⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, hbwd j b h⟩

/-- Walks between configurations are the walks between their encodings in the step relation
of the step check. -/
theorem within_enc_iff [DecidableEq N.Γ] [DecidableEq N.Q] (w : Word) (L : ℕ)
    (hL : w.length + 2 ≤ L) (k : ℕ) (α β : Config N w.length L) :
    Reachability.Within (stepRel (inputTrack w L)) k (enc α) (enc β) ↔
      Reachability.Within (cfgStep N w L) k α β :=
  within_map_iff (enc_injective hL) (fun A B => stepRel_iff w L hL A B) k α β

end Lax238815Proofs.Alternation.SpaceInTime
