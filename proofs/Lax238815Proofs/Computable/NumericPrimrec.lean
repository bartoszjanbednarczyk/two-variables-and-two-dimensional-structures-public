import Lax238815Proofs.Computable.NumericMachine

/-!
# The numeric step of a finite multi-stack Turing machine is primitive recursive

For a fixed machine of mathlib's type `Turing.FinTM2`, the step on numeric configurations
of the module `Lax238815Proofs.Computable.NumericMachine` is a primitive recursive function:
the tables of the program become functions on finite sets, and the stacks are lists of codes.
For a machine with an input and an output alphabet we also give the numeric initial
configuration of an input word and the output word read off a numeric configuration, both
primitive recursive, and we prove that iterating the numeric step from the initial
configuration finds the output of the machine.
-/

namespace Lax238815Proofs.Computable.NumericPrimrec

open Turing Lax238815Proofs.Computable.NumericMachine

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section Tuples

variable {α β : Type} [Primcodable α] [Primcodable β] {n : ℕ}

/-- Reading a fixed coordinate of a primitive recursive tuple is primitive recursive. -/
theorem primrec_apply {g : α → Fin n → β} (hg : Primrec g) (j : Fin n) :
    Primrec fun a => g a j :=
  Primrec.fin_app.comp hg (Primrec.const j)

/-- Replacing a fixed coordinate of a primitive recursive tuple by a primitive recursive
value is primitive recursive. -/
theorem primrec_update {g : α → Fin n → β} {v : α → β} (hg : Primrec g) (hv : Primrec v)
    (j : Fin n) : Primrec fun a => Function.update (g a) j (v a) := by
  refine Primrec.fin_curry.2 ?_
  have h : Primrec₂ fun (a : α) (i : Fin n) => if i = j then v a else g a i :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const j)) (hv.comp Primrec.fst)
      (Primrec.fin_app.comp (hg.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun a i => by simp [Function.update_apply]

end Tuples

section Step

variable (tm : FinTM2)

/-- The effect of a fixed statement on numeric states and stacks is primitive recursive. -/
theorem stepAux_primrec (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    Primrec fun p : Fin (Fintype.card tm.σ) × Stacks tm => stepAux tm q p.1 p.2 := by
  induction q with
  | push k f q ih =>
    exact ih.comp (Primrec.fst.pair (primrec_update Primrec.snd
      (Primrec.list_cons.comp
        ((Primrec.dom_finite fun v => symCode tm k (f ((stateEquiv tm).symm v))).comp
          Primrec.fst)
        (primrec_apply Primrec.snd _)) _))
  | peek k f q ih =>
    exact ih.comp (((Primrec.dom_finite
      fun x : Fin (Fintype.card tm.σ) × Option (Sym tm) =>
        stateEquiv tm (f ((stateEquiv tm).symm x.1) (x.2.bind (symDecode tm k)))).comp
      (Primrec.fst.pair (Primrec.list_head?.comp (primrec_apply Primrec.snd _)))).pair
      Primrec.snd)
  | pop k f q ih =>
    exact ih.comp (((Primrec.dom_finite
      fun x : Fin (Fintype.card tm.σ) × Option (Sym tm) =>
        stateEquiv tm (f ((stateEquiv tm).symm x.1) (x.2.bind (symDecode tm k)))).comp
      (Primrec.fst.pair (Primrec.list_head?.comp (primrec_apply Primrec.snd _)))).pair
      (primrec_update Primrec.snd (Primrec.list_tail.comp (primrec_apply Primrec.snd _)) _))
  | load a q ih =>
    exact ih.comp (((Primrec.dom_finite
      fun v => stateEquiv tm (a ((stateEquiv tm).symm v))).comp Primrec.fst).pair Primrec.snd)
  | branch f q₁ q₂ ih₁ ih₂ =>
    exact Primrec.cond ((Primrec.dom_finite fun v => f ((stateEquiv tm).symm v)).comp
      Primrec.fst) ih₁ ih₂
  | goto f =>
    exact (Primrec.option_some.comp ((Primrec.dom_finite
      fun v => labelEquiv tm (f ((stateEquiv tm).symm v))).comp Primrec.fst)).pair
      (Primrec.fst.pair Primrec.snd)
  | halt => exact (Primrec.const none).pair (Primrec.fst.pair Primrec.snd)

/-- The step of the machine on numeric configurations is primitive recursive. -/
theorem step_primrec : Primrec (step tm) := by
  have h : Primrec₂ fun (l : Fin (Fintype.card tm.Λ)) (N : NCfg tm) =>
      stepAux tm (tm.m ((labelEquiv tm).symm l)) N.2.1 N.2.2 :=
    Primrec.fin_curry₁.2 fun l =>
      (stepAux_primrec tm _).comp ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.snd.comp Primrec.snd))
  exact Primrec.option_casesOn Primrec.fst Primrec.id h.swap

/-- Iterating the numeric step is primitive recursive in the number of steps and the
configuration. -/
theorem iterate_step_primrec :
    Primrec fun p : NCfg tm × ℕ => (step tm)^[p.2] p.1 :=
  Primrec.nat_iterate Primrec.snd Primrec.fst ((step_primrec tm).comp Primrec.snd).to₂

end Step

section InputOutput

variable {Γ₀ Γ₁ : Type} (c : TM2ComputableAux Γ₀ Γ₁)

/-- The numeric initial configuration of the machine on an input word. -/
noncomputable def start (w : List Γ₀) : NCfg c.tm :=
  (some (labelEquiv c.tm c.tm.main), stateEquiv c.tm c.tm.initialState,
    Function.update (fun _ => []) (stackEquiv c.tm c.tm.k₀)
      (w.map fun a => symCode c.tm c.tm.k₀ (c.inputAlphabet.symm a)))

/-- The word over the output alphabet on the output stack of a numeric configuration. -/
noncomputable def result (N : NCfg c.tm) : List Γ₁ :=
  (N.2.2 (stackEquiv c.tm c.tm.k₁)).filterMap fun i =>
    (symDecode c.tm c.tm.k₁ i).map c.outputAlphabet

/-- Every letter of the input alphabet is in the list of all symbols. -/
theorem input_mem_symbols (tm : FinTM2) (a : tm.Γ tm.k₀) :
    (⟨tm.k₀, a⟩ : Σ k, tm.Γ k) ∈ symbols tm := by
  simp [symbols]

/-- The numeric initial configuration describes the initial configuration of the machine. -/
theorem decodeCfg_start (w : List Γ₀) :
    decodeCfg c.tm (start c w) = initList c.tm (w.map c.inputAlphabet.invFun) := by
  have hstk : decodeStacks c.tm (start c w).2.2 =
      (initList c.tm (w.map c.inputAlphabet.invFun)).stk := by
    funext k
    by_cases h : k = c.tm.k₀
    · subst h
      have hsome : ∀ a : Γ₀, symDecode c.tm c.tm.k₀
          (symCode c.tm c.tm.k₀ (c.inputAlphabet.symm a)) = some (c.inputAlphabet.symm a) :=
        fun a => symDecode_symCode c.tm (input_mem_symbols c.tm _)
      simp [decodeStacks, start, initList, List.filterMap_map, hsome]
    · simp [decodeStacks, start, initList, h]
  have hl : (start c w).1.map (labelEquiv c.tm).symm = some c.tm.main := by simp [start]
  have hv : (stateEquiv c.tm).symm (start c w).2.1 = c.tm.initialState := by simp [start]
  unfold decodeCfg
  rw [hstk, hl, hv]
  rfl

/-- If a numeric configuration describes the halting configuration of the machine with a
given output word, then that word is read off the numeric configuration. -/
theorem result_of_decodeCfg {N : NCfg c.tm} {out : List Γ₁}
    (h : decodeCfg c.tm N = haltList c.tm (out.map c.outputAlphabet.invFun)) :
    result c N = out := by
  have hstk : (decodeCfg c.tm N).stk c.tm.k₁ = out.map c.outputAlphabet.invFun := by
    rw [h]
    simp [haltList]
  have hmap : result c N = ((decodeCfg c.tm N).stk c.tm.k₁).map c.outputAlphabet := by
    simp [result, decodeCfg, decodeStacks, List.map_filterMap]
  rw [hmap, hstk]
  simp

variable {c} in
/-- If the machine outputs a word on an input word, then every sufficiently long iteration
of the numeric step from the numeric initial configuration is halted. -/
theorem halted_iterate {w : List Γ₀} {out : List Γ₁}
    (h : TM2Outputs c.tm (w.map c.inputAlphabet.invFun)
      (some (out.map c.outputAlphabet.invFun)))
    {m : ℕ} (hm : h.steps ≤ m) : ((step c.tm)^[m] (start c w)).1 = none := by
  have hn : decodeCfg c.tm ((step c.tm)^[h.steps] (start c w)) =
      haltList c.tm (out.map c.outputAlphabet.invFun) :=
    iterate_step_decode c.tm _ _ _ (by rw [decodeCfg_start]; exact h.evals_in_steps)
  have hn1 : ((step c.tm)^[h.steps] (start c w)).1 = none :=
    (decodeCfg_l_eq_none c.tm).1 (by rw [hn]; rfl)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_step_of_halted c.tm hn1]
  exact hn1

variable {c} in
/-- If the machine outputs a word on an input word, then that word is read off any halted
iteration of the numeric step from the numeric initial configuration. -/
theorem result_iterate {w : List Γ₀} {out : List Γ₁}
    (h : TM2Outputs c.tm (w.map c.inputAlphabet.invFun)
      (some (out.map c.outputAlphabet.invFun)))
    {m : ℕ} (hm : ((step c.tm)^[m] (start c w)).1 = none) :
    result c ((step c.tm)^[m] (start c w)) = out := by
  have hn : decodeCfg c.tm ((step c.tm)^[h.steps] (start c w)) =
      haltList c.tm (out.map c.outputAlphabet.invFun) :=
    iterate_step_decode c.tm _ _ _ (by rw [decodeCfg_start]; exact h.evals_in_steps)
  have hn1 : ((step c.tm)^[h.steps] (start c w)).1 = none :=
    (decodeCfg_l_eq_none c.tm).1 (by rw [hn]; rfl)
  have heq : (step c.tm)^[m] (start c w) = (step c.tm)^[h.steps] (start c w) := by
    rcases le_total m h.steps with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, Nat.add_comm, Function.iterate_add_apply, iterate_step_of_halted c.tm hm]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, Nat.add_comm, Function.iterate_add_apply, iterate_step_of_halted c.tm hn1]
  rw [heq]
  exact result_of_decodeCfg c hn

/-- The numeric initial configuration is a primitive recursive function of the input
word. -/
theorem start_primrec [Primcodable Γ₀] : Primrec (start c) := by
  have : Finite Γ₀ := Finite.of_equiv _ c.inputAlphabet
  have hcode : Primrec₂ fun (_ : List Γ₀) (a : Γ₀) =>
      symCode c.tm c.tm.k₀ (c.inputAlphabet.symm a) :=
    ((Primrec.dom_finite fun a : Γ₀ => symCode c.tm c.tm.k₀ (c.inputAlphabet.symm a)).comp
      Primrec.snd).to₂
  have hmap : Primrec fun w : List Γ₀ =>
      w.map fun a => symCode c.tm c.tm.k₀ (c.inputAlphabet.symm a) :=
    Primrec.list_map Primrec.id hcode
  exact (Primrec.const _).pair ((Primrec.const _).pair
    (primrec_update (Primrec.const _) hmap _))

/-- The output word is a primitive recursive function of the numeric configuration. -/
theorem result_primrec [Primcodable Γ₁] : Primrec (result c) := by
  have hdec : Primrec₂ fun (_ : NCfg c.tm) (i : Sym c.tm) =>
      (symDecode c.tm c.tm.k₁ i).map c.outputAlphabet :=
    ((Primrec.dom_finite fun i : Sym c.tm =>
      (symDecode c.tm c.tm.k₁ i).map c.outputAlphabet).comp Primrec.snd).to₂
  exact Primrec.listFilterMap (primrec_apply (Primrec.snd.comp Primrec.snd) _) hdec

end InputOutput

end Lax238815Proofs.Computable.NumericPrimrec
