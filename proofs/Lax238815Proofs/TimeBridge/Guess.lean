import Lax238815Proofs.TimeBridge.Layout

/-!
# Guessing a word of bounded length

A nondeterministic stack program that guesses a word bit by bit and pushes it onto a stack
`dst`. Every round removes one symbol from a budget stack `src` and guesses two bits: whether
to go on, and the next letter. The program stops when it guesses to stop or when the budget
is exhausted, so the guessed word is at most as long as the budget, every such word can be
guessed, and every branch executes at most ten instructions per symbol of the budget, and ten
more. The program is modelled on `InclusionAux/ChoiceProofs/GuessWord.lean` of lax-434930
(Apache-2.0), whose loop always uses up the whole budget; here a second guess decides whether
to go on, so the guessed word may be shorter than the budget.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux.ChoiceProofs
open scoped Classical

noncomputable section

/-- The registers of the glue code of the certificate machine: a flag that controls the
loops, a bit, and the last input symbol read. -/
structure Glue where
  /-- The flag that controls the loops. -/
  flag : Bool
  /-- The guessed bit, or the answer. -/
  bit : Bool
  /-- The last input symbol read. -/
  sym : InputSymbol
  deriving Fintype

variable {K Γ τ : Type} (inj : Glue → τ) (prj : τ → Glue) (src dst : K) (bit : Bool → Γ)

/-- The deterministic end of a round: remove a symbol from the budget, clear the flag if
there was none, and push the guessed letter if the flag is still set. -/
def guessTail : Command K Γ τ :=
  .seq (.pop (fun _ => src) (fun s v => inj {prj s with flag := (prj s).flag && v.isSome}))
    (.branch (fun s => (prj s).flag) (.push (fun _ => dst) (fun s => bit (prj s).bit)) .skip)

/-- One round: guess the flag, guess a letter, and run the deterministic end. -/
def guessBody : ChoiceLanguage.Command K Γ τ :=
  .seq (.choose (fun s b => inj {prj s with flag := b}))
    (.seq (.choose (fun s b => inj {prj s with bit := b}))
      (.det (guessTail inj prj src dst bit)))

/-- The guessing loop: repeat the round while the flag is set. -/
def guessCode : ChoiceLanguage.Command K Γ τ :=
  .loop (fun s => (prj s).flag) (guessBody inj prj src dst bit)

/-- The data after the deterministic end of a round. -/
def tailResult (d : Data K Γ τ) : Data K Γ τ :=
  if (prj (popped d src
      (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})).state).flag then
    pushed (popped d src (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})) dst
      (bit (prj (popped d src
        (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})).state).bit)
  else popped d src (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})

/-- The data after the flag `a` and the letter `b` are guessed. -/
def chosen (d : Data K Γ τ) (a b : Bool) : Data K Γ τ :=
  assigned (assigned d (inj {prj d.state with flag := a}))
    (inj {prj (inj {prj d.state with flag := a}) with bit := b})

/-- The data after a round in which the flag `a` and the letter `b` are guessed. -/
def guessStep (d : Data K Γ τ) (a b : Bool) : Data K Γ τ :=
  tailResult inj prj src dst bit (chosen inj prj d a b)

variable {inj prj src dst bit}

/-- The deterministic end of a round executes four instructions. -/
lemma guessTail_execT (hne : src ≠ dst) (w : Word) (bound : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hb : (d.store dst).length + 1 < bound) :
    ExecT w bound (guessTail inj prj src dst bit) d (tailResult inj prj src dst bit d) 4 := by
  have hp : ExecT w bound (.pop (fun _ => src)
      (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})) d
      (popped d src (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})) 1 :=
    .pop d _ _ hd
  cases hf : (prj (popped d src
      (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})).state).flag with
  | false =>
    have hr : tailResult inj prj src dst bit d =
        popped d src (fun s v => inj {prj s with flag := (prj s).flag && v.isSome}) := by
      simp [tailResult, hf]
    rw [hr]
    exact ExecT.seq hp (ExecT.branch_false hf (ExecT.skip _ hp.good.2))
  | true =>
    have hr : tailResult inj prj src dst bit d =
        pushed (popped d src (fun s v => inj {prj s with flag := (prj s).flag && v.isSome}))
          dst (bit (prj (popped d src
            (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})).state).bit) := by
      simp [tailResult, hf]
    rw [hr]
    have hg := good_pushed hp.good.2 dst
      (bit (prj (popped d src
        (fun s v => inj {prj s with flag := (prj s).flag && v.isSome})).state).bit)
      (by simpa [popped, Function.update_of_ne (Ne.symm hne)] using hb)
    exact ExecT.seq hp (ExecT.branch_true hf (ExecT.push _ _ _ hp.good.2 hg))

/-- After the two guesses, the deterministic end of the round leads to the data of the
round. -/
lemma guessStep_execT (hne : src ≠ dst) (w : Word) (bound : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hb : (d.store dst).length + 1 < bound) (a b : Bool) :
    ExecT w bound (guessTail inj prj src dst bit) (chosen inj prj d a b)
      (guessStep inj prj src dst bit d a b) 4 :=
  guessTail_execT hne w bound (chosen inj prj d a b) hd hb

/-- The effect of a round on the state, the input head and the stacks. -/
lemma guessStep_spec (hprj : ∀ g, prj (inj g) = g) (hne : src ≠ dst) (d : Data K Γ τ)
    (g : Glue) (hs : d.state = inj g) (a b : Bool) :
    (guessStep inj prj src dst bit d a b).state =
        inj ⟨a && (d.store src).head?.isSome, b, g.sym⟩ ∧
      (guessStep inj prj src dst bit d a b).inputHead = d.inputHead ∧
      (guessStep inj prj src dst bit d a b).store src = (d.store src).tail ∧
      (guessStep inj prj src dst bit d a b).store dst =
        (if (a && (d.store src).head?.isSome) = true then bit b :: d.store dst
          else d.store dst) ∧
      ∀ k, k ≠ src → k ≠ dst → (guessStep inj prj src dst bit d a b).store k = d.store k := by
  cases h : (a && (d.store src).head?.isSome) with
  | false =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [guessStep, chosen, tailResult, popped, assigned, hprj, hs, h]
    · simp [guessStep, chosen, tailResult, popped, assigned, hprj, h]
    · simp [guessStep, chosen, tailResult, popped, assigned, hprj, h]
    · simp [guessStep, chosen, tailResult, popped, assigned, hprj, h,
        Function.update_of_ne (Ne.symm hne)]
    · intro k hks hkd
      simp [guessStep, chosen, tailResult, popped, assigned, hprj, h, Function.update_of_ne hks]
  | true =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [guessStep, chosen, tailResult, popped, pushed, assigned, hprj, hs, h]
    · simp [guessStep, chosen, tailResult, popped, pushed, assigned, hprj, h]
    · simp [guessStep, chosen, tailResult, popped, pushed, assigned, hprj, h,
        Function.update_of_ne hne]
    · simp [guessStep, chosen, tailResult, popped, pushed, assigned, hprj, h,
        Function.update_of_ne (Ne.symm hne)]
    · intro k hks hkd
      simp [guessStep, chosen, tailResult, popped, pushed, assigned, hprj, h,
        Function.update_of_ne hks, Function.update_of_ne hkd]

/-- A round can guess any flag and any letter. -/
lemma guessBody_exec (hne : src ≠ dst) (w : Word) (bound : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hb : (d.store dst).length + 1 < bound) (a b : Bool) :
    ChoiceLanguage.Exec w bound (guessBody inj prj src dst bit) d
      (guessStep inj prj src dst bit d a b) :=
  .seq (.choose d _ a hd) (.seq (.choose _ _ b hd)
    (.det (guessStep_execT hne w bound d hd hb a b).exec))

/-- The executions of a round are given by the guessed flag and letter. -/
lemma guessBody_exec_iff (hne : src ≠ dst) (w : Word) (bound : ℕ) (d e : Data K Γ τ)
    (hd : Good w bound d) (hb : (d.store dst).length + 1 < bound) :
    ChoiceLanguage.Exec w bound (guessBody inj prj src dst bit) d e ↔
      ∃ a b, e = guessStep inj prj src dst bit d a b := by
  constructor
  · intro h
    cases h with
    | seq h₁ hrest =>
      cases h₁ with
      | choose _ _ a _ =>
        cases hrest with
        | seq h₂ h₃ =>
          cases h₂ with
          | choose _ _ b _ =>
            cases h₃ with
            | det h₄ =>
              exact ⟨a, b, ChoiceLanguage.deterministic_exec_unique h₄
                (guessStep_execT hne w bound d hd hb a b).exec⟩
  · rintro ⟨a, b, rfl⟩
    exact guessBody_exec hne w bound d hd hb a b

/-- Every branch of a round executes at most eight instructions. -/
lemma guessBody_totalT (hne : src ≠ dst) (w : Word) (bound : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hb : (d.store dst).length + 1 < bound) :
    TotalT w bound (guessBody inj prj src dst bit) d 8 := by
  refine TotalT.seq (n := 1) (m := 6) (.choose d _ hd) ?_
  intro e he
  cases he with
  | choose _ _ a _ =>
    refine TotalT.seq (n := 1) (m := 4) (.choose _ _ hd) ?_
    intro e' he'
    cases he' with
    | choose _ _ b _ => exact .det (guessStep_execT hne w bound d hd hb a b)

/-- The guessing loop stops at once if the flag is not set. -/
lemma guess_stop (hprj : ∀ g, prj (inj g) = g) {w : Word} {bound : ℕ} {d e : Data K Γ τ}
    {g : Glue} (hs : d.state = inj g) (hf : g.flag = false)
    (he : ChoiceLanguage.Exec w bound (guessCode inj prj src dst bit) d e) : e = d := by
  have he' : ChoiceLanguage.Exec w bound
      (.loop (fun s => (prj s).flag) (guessBody inj prj src dst bit)) d e := he
  cases he' with
  | loop_false => rfl
  | loop_true ht _ _ => simp [hs, hprj, hf] at ht

/-- Every branch of the guessing loop executes at most ten instructions for every symbol of
the budget, and ten more. -/
lemma guess_totalT (hprj : ∀ g, prj (inj g) = g) (hne : src ≠ dst) (w : Word) (bound : ℕ)
    (L : ℕ) (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d)
    (hsrc : (d.store src).length = L) (hb : (d.store dst).length + L + 1 < bound) :
    TotalT w bound (guessCode inj prj src dst bit) d ((L + 1) * 10) := by
  induction L generalizing d g with
  | zero =>
    cases hf : g.flag with
    | false =>
      exact (TotalT.loop_false _ _ d hd (by simp [hs, hprj, hf])).weaken (Nat.zero_le _)
    | true =>
      refine (TotalT.loop_true (n := 8) (m := 0) (by simp [hs, hprj, hf])
        (guessBody_totalT hne w bound d hd (by omega)) ?_).weaken (by omega)
      intro e he
      obtain ⟨a, b, rfl⟩ := (guessBody_exec_iff hne w bound d _ hd (by omega)).mp he
      obtain ⟨hst, -, -, -, -⟩ := guessStep_spec (bit := bit) hprj hne d g hs a b
      have hnil : d.store src = [] := List.length_eq_zero_iff.mp hsrc
      exact .loop_false _ _ _ he.good.2 (by simp [hst, hprj, hnil])
  | succ L ih =>
    cases hf : g.flag with
    | false =>
      exact (TotalT.loop_false _ _ d hd (by simp [hs, hprj, hf])).weaken (Nat.zero_le _)
    | true =>
      refine (TotalT.loop_true (n := 8) (m := (L + 1) * 10) (by simp [hs, hprj, hf])
        (guessBody_totalT hne w bound d hd (by omega)) ?_).weaken (by omega)
      intro e he
      obtain ⟨a, b, rfl⟩ := (guessBody_exec_iff hne w bound d _ hd (by omega)).mp he
      obtain ⟨hst, -, hsrc', hdst', -⟩ := guessStep_spec (bit := bit) hprj hne d g hs a b
      refine ih _ _ hst he.good.2 (by rw [hsrc']; simp [hsrc]) ?_
      rw [hdst']
      split
      · simp only [List.length_cons]
        omega
      · omega

/-- Soundness of the guessing loop: every execution pushes a word that is at most as long as
the budget, and changes nothing else but the budget and the registers. -/
lemma guess_sound (hprj : ∀ g, prj (inj g) = g) (hne : src ≠ dst) (w : Word) (bound : ℕ)
    (L : ℕ) (d e : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d)
    (hsrc : (d.store src).length = L) (hb : (d.store dst).length + L + 1 < bound)
    (he : ChoiceLanguage.Exec w bound (guessCode inj prj src dst bit) d e) :
    ∃ ys : List Bool, ys.length ≤ L ∧ e.store dst = ys.map bit ++ d.store dst ∧
      e.inputHead = d.inputHead ∧ (∃ b, e.state = inj ⟨false, b, g.sym⟩) ∧
      ∀ k, k ≠ src → k ≠ dst → e.store k = d.store k := by
  induction L generalizing d g with
  | zero =>
    cases hf : g.flag with
    | false =>
      obtain rfl := guess_stop hprj hs hf he
      refine ⟨[], by simp, by simp, rfl, ⟨g.bit, ?_⟩, fun _ _ _ => rfl⟩
      rw [hs]; cases g; simp_all
    | true =>
      obtain ⟨f, hbody, hrest⟩ := ChoiceLanguage.exec_loop_true he (by simp [hs, hprj, hf])
      obtain ⟨a, b, rfl⟩ := (guessBody_exec_iff hne w bound d _ hd (by omega)).mp hbody
      obtain ⟨hst, hih, -, hdst', hk⟩ := guessStep_spec (bit := bit) hprj hne d g hs a b
      have hnil : d.store src = [] := List.length_eq_zero_iff.mp hsrc
      simp only [hnil, List.head?_nil, Option.isSome_none, Bool.and_false] at hst hdst'
      obtain rfl := guess_stop hprj hst rfl hrest
      exact ⟨[], by simp, by simpa using hdst', hih, ⟨b, hst⟩, hk⟩
  | succ L ih =>
    cases hf : g.flag with
    | false =>
      obtain rfl := guess_stop hprj hs hf he
      refine ⟨[], by simp, by simp, rfl, ⟨g.bit, ?_⟩, fun _ _ _ => rfl⟩
      rw [hs]; cases g; simp_all
    | true =>
      obtain ⟨f, hbody, hrest⟩ := ChoiceLanguage.exec_loop_true he (by simp [hs, hprj, hf])
      obtain ⟨a, b, rfl⟩ := (guessBody_exec_iff hne w bound d _ hd (by omega)).mp hbody
      obtain ⟨hst, hih, hsrc', hdst', hk⟩ := guessStep_spec (bit := bit) hprj hne d g hs a b
      cases hfl : (a && (d.store src).head?.isSome) with
      | false =>
        rw [hfl] at hst hdst'
        obtain rfl := guess_stop hprj hst rfl hrest
        exact ⟨[], by simp, by simpa using hdst', hih, ⟨b, hst⟩, hk⟩
      | true =>
        rw [hfl] at hst hdst'
        simp only [if_true] at hdst'
        obtain ⟨ys, hys, hdste, hie, ⟨b', hse⟩, hke⟩ := ih _ _ hst hbody.good.2
          (by rw [hsrc']; simp [hsrc])
          (by rw [hdst']; simp only [List.length_cons]; omega) hrest
        refine ⟨ys ++ [b], by simp; omega, ?_, hie.trans hih, ⟨b', hse⟩, ?_⟩
        · rw [hdste, hdst']
          simp
        · intro k hks hkd
          rw [hke k hks hkd, hk k hks hkd]

/-- Completeness of the guessing loop: every word that is at most as long as the budget is
pushed, in reverse, by some execution, which changes nothing else but the budget and the
registers. -/
lemma guess_complete (hprj : ∀ g, prj (inj g) = g) (hne : src ≠ dst) (w : Word) (bound : ℕ)
    (ys : List Bool) (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g)
    (hf : g.flag = true) (hd : Good w bound d) (hys : ys.length ≤ (d.store src).length)
    (hb : (d.store dst).length + (d.store src).length + 1 < bound) :
    ∃ e, ChoiceLanguage.Exec w bound (guessCode inj prj src dst bit) d e ∧
      e.store dst = ys.reverse.map bit ++ d.store dst ∧
      e.inputHead = d.inputHead ∧ (∃ b, e.state = inj ⟨false, b, g.sym⟩) ∧
      ∀ k, k ≠ src → k ≠ dst → e.store k = d.store k := by
  induction ys generalizing d g with
  | nil =>
    have hbody := guessBody_exec (inj := inj) (prj := prj) (bit := bit) hne w bound d hd
      (by omega) false false
    obtain ⟨hst, hih, -, hdst', hk⟩ := guessStep_spec (bit := bit) hprj hne d g hs false false
    simp only [Bool.false_and] at hst hdst'
    refine ⟨_, .loop_true (by simp [hs, hprj, hf]) hbody
      (.loop_false _ _ _ hbody.good.2 (by simp [hst, hprj])), by simpa using hdst', hih,
      ⟨false, hst⟩, hk⟩
  | cons y ys ih =>
    have hbody := guessBody_exec (inj := inj) (prj := prj) (bit := bit) hne w bound d hd
      (by omega) true y
    obtain ⟨hst, hih, hsrc', hdst', hk⟩ := guessStep_spec (bit := bit) hprj hne d g hs true y
    obtain ⟨x, xs, hx⟩ : ∃ x xs, d.store src = x :: xs := by
      cases hl : d.store src with
      | nil => rw [hl] at hys; simp at hys
      | cons x xs => exact ⟨x, xs, rfl⟩
    simp only [hx, List.head?_cons, Option.isSome_some, Bool.and_self, if_true,
      List.tail_cons] at hst hdst' hsrc'
    simp only [hx, List.length_cons] at hys hb
    obtain ⟨e, hloop, hdste, hie, ⟨b', hse⟩, hke⟩ := ih _ _ hst rfl hbody.good.2
      (by rw [hsrc']; simpa using hys)
      (by rw [hsrc', hdst']; simp only [List.length_cons]; omega)
    refine ⟨e, .loop_true (by simp [hs, hprj, hf]) hbody hloop, ?_, hie.trans hih,
      ⟨b', hse⟩, ?_⟩
    · rw [hdste, hdst']
      simp
    · intro k hks hkd
      rw [hke k hks hkd, hk k hks hkd]

end

end Lax238815Proofs.TimeBridge
