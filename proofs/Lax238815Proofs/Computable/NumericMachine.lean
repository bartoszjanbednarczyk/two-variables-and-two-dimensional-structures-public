import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Primrec.List

/-!
# A numeric view of a finite multi-stack Turing machine

For a fixed machine of mathlib's type `Turing.FinTM2` we describe its configurations by
finite data: the label and the internal state by their numbers, and each stack by a list of
codes of symbols. Only finitely many symbols can ever occur on the stacks (the letters of the
input alphabet and the symbols that some instruction of the program pushes), so the codes
range over a finite set, although the stack alphabets other than the input alphabet may be
infinite. We define the step of the machine on these numeric configurations and prove that
decoding commutes with it.
-/

namespace Lax238815Proofs.Computable.NumericMachine

open Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (tm : FinTM2)

/-- The symbols that a statement can push, each with the stack it is pushed on. -/
noncomputable def pushed : TM2.Stmt tm.Γ tm.Λ tm.σ → List (Σ k, tm.Γ k)
  | .push k f q => ((Finset.univ : Finset tm.σ).toList.map fun v => ⟨k, f v⟩) ++ pushed q
  | .peek _ _ q => pushed q
  | .pop _ _ q => pushed q
  | .load _ q => pushed q
  | .branch _ q₁ q₂ => pushed q₁ ++ pushed q₂
  | .goto _ => []
  | .halt => []

/-- All symbols that can occur on the stacks of the machine: the symbols pushed by its
program and the letters of the input alphabet. -/
noncomputable def symbols : List (Σ k, tm.Γ k) :=
  ((Finset.univ : Finset tm.Λ).toList.flatMap fun l => pushed tm (tm.m l)) ++
    (Finset.univ : Finset (tm.Γ tm.k₀)).toList.map fun a => ⟨tm.k₀, a⟩

/-- The codes of symbols: positions in the list of all symbols, and one spare code. -/
abbrev Sym : Type := Fin ((symbols tm).length + 1)

open Classical in
/-- The code of a symbol of the stack `k`: its first position in the list of all symbols, and
the spare code if the symbol is not in the list. -/
noncomputable def symCode (k : tm.K) (x : tm.Γ k) : Sym tm :=
  ⟨(symbols tm).idxOf ⟨k, x⟩, Nat.lt_succ_of_le List.idxOf_le_length⟩

open Classical in
/-- The symbol of the stack `k` with a given code. Every code yields a symbol unless the
alphabet of the stack `k` is empty; a code that does not point to a symbol of this stack
yields an arbitrary one. -/
noncomputable def symDecode (k : tm.K) (i : Sym tm) : Option (tm.Γ k) :=
  if h : Nonempty (tm.Γ k) then
    some (((symbols tm)[(i : ℕ)]?.bind fun p =>
      if hp : p.1 = k then some (hp ▸ p.2) else none).getD (Classical.choice h))
  else none

/-- A symbol in the list of all symbols is recovered from its code. -/
theorem symDecode_symCode {k : tm.K} {x : tm.Γ k} (hx : (⟨k, x⟩ : Σ k, tm.Γ k) ∈ symbols tm) :
    symDecode tm k (symCode tm k x) = some x := by
  classical
  have hne : Nonempty (tm.Γ k) := ⟨x⟩
  simp [symDecode, symCode, hne, List.getElem?_idxOf hx]

/-- Either every code yields a symbol of the stack `k`, or the alphabet of this stack is
empty. -/
theorem symDecode_isSome_or_isEmpty (k : tm.K) :
    (∀ i, (symDecode tm k i).isSome) ∨ IsEmpty (tm.Γ k) := by
  by_cases h : Nonempty (tm.Γ k)
  · exact Or.inl fun i => by simp [symDecode, h]
  · exact Or.inr (not_nonempty_iff.1 h)

/-- The top of a decoded stack is the decoded top of the stack of codes. -/
theorem head?_filterMap_symDecode (k : tm.K) (L : List (Sym tm)) :
    (L.filterMap (symDecode tm k)).head? = L.head?.bind (symDecode tm k) := by
  rcases symDecode_isSome_or_isEmpty tm k with h | h
  · cases L with
    | nil => rfl
    | cons i L =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h i)
      simp [ha]
  · exact Subsingleton.elim _ _

/-- Decoding commutes with removing the top of a stack. -/
theorem tail_filterMap_symDecode (k : tm.K) (L : List (Sym tm)) :
    (L.filterMap (symDecode tm k)).tail = L.tail.filterMap (symDecode tm k) := by
  rcases symDecode_isSome_or_isEmpty tm k with h | h
  · cases L with
    | nil => rfl
    | cons i L =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h i)
      simp [ha]
  · exact Subsingleton.elim _ _

/-- The numbering of the labels of the machine. -/
noncomputable def labelEquiv : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ

/-- The numbering of the internal states of the machine. -/
noncomputable def stateEquiv : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ

/-- The numbering of the stacks of the machine. -/
noncomputable def stackEquiv : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K

/-- Numeric stacks: for each number of a stack, a list of codes of symbols. -/
abbrev Stacks : Type := Fin (Fintype.card tm.K) → List (Sym tm)

/-- Numeric configurations: the number of the current label (or none if the machine has
halted), the number of the internal state, and the numeric stacks. -/
abbrev NCfg : Type := Option (Fin (Fintype.card tm.Λ)) × Fin (Fintype.card tm.σ) × Stacks tm

/-- The stacks described by numeric stacks. -/
noncomputable def decodeStacks (S : Stacks tm) : ∀ k, List (tm.Γ k) :=
  fun k => (S (stackEquiv tm k)).filterMap (symDecode tm k)

/-- The configuration described by a numeric configuration. -/
noncomputable def decodeCfg (N : NCfg tm) : tm.Cfg :=
  ⟨N.1.map (labelEquiv tm).symm, (stateEquiv tm).symm N.2.1, decodeStacks tm N.2.2⟩

/-- Decoding commutes with replacing one stack. -/
theorem decodeStacks_update (S : Stacks tm) (k : tm.K) (L : List (Sym tm)) :
    decodeStacks tm (Function.update S (stackEquiv tm k) L) =
      Function.update (decodeStacks tm S) k (L.filterMap (symDecode tm k)) := by
  funext k'
  by_cases h : k' = k
  · subst h
    simp [decodeStacks]
  · have h' : stackEquiv tm k' ≠ stackEquiv tm k := (stackEquiv tm).injective.ne h
    simp [decodeStacks, Function.update_of_ne h, Function.update_of_ne h']

/-- The effect of a statement on a numeric state and numeric stacks. -/
noncomputable def stepAux :
    TM2.Stmt tm.Γ tm.Λ tm.σ → Fin (Fintype.card tm.σ) → Stacks tm → NCfg tm
  | .push k f q, v, S =>
    stepAux q v (Function.update S (stackEquiv tm k)
      (symCode tm k (f ((stateEquiv tm).symm v)) :: S (stackEquiv tm k)))
  | .peek k f q, v, S =>
    stepAux q (stateEquiv tm (f ((stateEquiv tm).symm v)
      ((S (stackEquiv tm k)).head?.bind (symDecode tm k)))) S
  | .pop k f q, v, S =>
    stepAux q (stateEquiv tm (f ((stateEquiv tm).symm v)
      ((S (stackEquiv tm k)).head?.bind (symDecode tm k))))
      (Function.update S (stackEquiv tm k) (S (stackEquiv tm k)).tail)
  | .load a q, v, S => stepAux q (stateEquiv tm (a ((stateEquiv tm).symm v))) S
  | .branch f q₁ q₂, v, S =>
    cond (f ((stateEquiv tm).symm v)) (stepAux q₁ v S) (stepAux q₂ v S)
  | .goto f, v, S => (some (labelEquiv tm (f ((stateEquiv tm).symm v))), v, S)
  | .halt, v, S => (none, v, S)

/-- Decoding commutes with the effect of a statement all of whose pushed symbols are in the
list of all symbols. -/
theorem stepAux_decode (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : pushed tm q ⊆ symbols tm)
    (v : Fin (Fintype.card tm.σ)) (S : Stacks tm) :
    TM2.stepAux q ((stateEquiv tm).symm v) (decodeStacks tm S) =
      decodeCfg tm (stepAux tm q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have hmem : (⟨k, f ((stateEquiv tm).symm v)⟩ : Σ k, tm.Γ k) ∈ symbols tm :=
      hq (by simp [pushed])
    have hq' : pushed tm q ⊆ symbols tm := fun p hp => hq (by simp [pushed, hp])
    rw [stepAux, ← ih hq', decodeStacks_update, List.filterMap_cons, symDecode_symCode tm hmem]
    rfl
  | peek k f q ih =>
    rw [stepAux, ← ih hq, Equiv.symm_apply_apply]
    simp only [TM2.stepAux, decodeStacks, head?_filterMap_symDecode]
  | pop k f q ih =>
    rw [stepAux, ← ih hq, Equiv.symm_apply_apply, decodeStacks_update]
    simp only [TM2.stepAux, decodeStacks, head?_filterMap_symDecode, tail_filterMap_symDecode]
  | load a q ih =>
    rw [stepAux, ← ih hq, Equiv.symm_apply_apply]
    rfl
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hq₁ : pushed tm q₁ ⊆ symbols tm := fun p hp => hq (by simp [pushed, hp])
    have hq₂ : pushed tm q₂ ⊆ symbols tm := fun p hp => hq (by simp [pushed, hp])
    rw [stepAux, TM2.stepAux, ih₁ hq₁, ih₂ hq₂]
    cases f ((stateEquiv tm).symm v) <;> rfl
  | goto f => simp [stepAux, decodeCfg]
  | halt => simp [stepAux, decodeCfg]

/-- One step of the machine on numeric configurations; a halted configuration stays as it
is. -/
noncomputable def step (N : NCfg tm) : NCfg tm :=
  Option.casesOn N.1 N fun l => stepAux tm (tm.m ((labelEquiv tm).symm l)) N.2.1 N.2.2

/-- The symbols pushed by the statement of any label are in the list of all symbols. -/
theorem pushed_subset_symbols (l : tm.Λ) : pushed tm (tm.m l) ⊆ symbols tm := by
  intro p hp
  simp only [symbols, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]
  exact Or.inl ⟨l, hp⟩

/-- A numeric configuration without a label is halted: the machine has no step from the
configuration it describes, and the numeric step leaves it as it is. -/
theorem step_of_halted {N : NCfg tm} (h : N.1 = none) :
    tm.step (decodeCfg tm N) = none ∧ step tm N = N := by
  obtain ⟨l, v, S⟩ := N
  subst h
  exact ⟨rfl, rfl⟩

/-- On a numeric configuration with a label, the numeric step describes the step of the
machine. -/
theorem step_of_running {N : NCfg tm} (h : N.1 ≠ none) :
    tm.step (decodeCfg tm N) = some (decodeCfg tm (step tm N)) := by
  obtain ⟨l, v, S⟩ := N
  cases l with
  | none => exact absurd rfl h
  | some l =>
    simp only [decodeCfg, Option.map_some, FinTM2.step, TM2.step, step]
    rw [stepAux_decode tm _ (pushed_subset_symbols tm _)]
    rfl

/-- Iterating a partial step function from a missing configuration yields nothing. -/
theorem iterate_none {C : Type} (f : C → Option C) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- If the machine reaches a configuration in `n` steps from the configuration described by
a numeric configuration, then `n` numeric steps lead to a description of it. -/
theorem iterate_step_decode (n : ℕ) (N : NCfg tm) (c : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some (decodeCfg tm N)) = some c) :
    decodeCfg tm ((step tm)^[n] N) = c := by
  induction n generalizing N with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases hN : N.1 = none
    · have h' : flip bind tm.step (some (decodeCfg tm N)) = none := (step_of_halted tm hN).1
      rw [h', iterate_none] at h
      exact absurd h (by simp)
    · have h' : flip bind tm.step (some (decodeCfg tm N)) = some (decodeCfg tm (step tm N)) :=
        step_of_running tm hN
      rw [h'] at h
      exact ih _ h

/-- A halted numeric configuration is not changed by any number of numeric steps. -/
theorem iterate_step_of_halted {N : NCfg tm} (h : N.1 = none) (n : ℕ) :
    (step tm)^[n] N = N :=
  Function.iterate_fixed (step_of_halted tm h).2 n

/-- A numeric configuration is halted exactly if the configuration it describes is. -/
theorem decodeCfg_l_eq_none {N : NCfg tm} : (decodeCfg tm N).l = none ↔ N.1 = none := by
  simp [decodeCfg]

end Lax238815Proofs.Computable.NumericMachine
