import Lax238815Proofs.SpaceBridge.Steps
import Lax238815Proofs.SpaceBridge.Paths

/-!
# The loop of the walk machine

One round of the walk machine either rejects, or it replaces the current word `c` by a
guessed word `y` such that the verifier accepts the pair of the input and `c ++ true :: y`,
and it increments the counter. Every branch of a round terminates. Since the counter cannot
be incremented for ever, every branch of the loop terminates, and the loop has an accepting
branch exactly if a path of the step relation leads from the current word to the empty word
within the number of rounds that the counter still allows. A shortest path has fewer than
`2 ^ (g(|w|) + 1)` steps, which the counter allows from zero. Hence the walk machine decides
the language of the inputs with a path of at least one step that leaves the empty word and
first returns to it at its end (`Wins`), within the bound `space` on its work tape
(`WalkMachine.nspace`), and this bound is polynomial in the length of the input, the bound of
the layout and its time (`WalkMachine.space_le`).
-/

namespace Lax238815Proofs.SpaceBridge

open Turing Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open Lax434930.Certificates
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux Lax434930Proofs.InclusionAux.ChoiceProofs
open Lax238815Proofs.TimeBridge

noncomputable section

namespace WalkMachine

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Word → Bool} (M : TM2ComputableInPolyTime id Computability.encodeBool f)
variable {g t : ℕ → ℕ} (L : Layout g t)

/-- The budget and the stack of the guessed word are different stacks. -/
private lemma budget_ne_next : budget M L ≠ next M L := by
  simp [budget, next]

variable {M} in
/-- The guessing loop has room for a word as long as the budget. -/
private lemma guess_lt_space (n : ℕ) : 0 + g n + 1 < space M g t n := by
  unfold space
  omega

/-- After the preparation, a guessed word `y` on its stack and unchanged other stacks keep
the invariant. -/
private lemma inv_after_guess {w : Word}
    {d e : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)} {c v : Word}
    (h : Inv M L w d c v) (hg : Good w (space M g t w.length) e)
    (hk : ∀ k, k ≠ budget M L → k ≠ next M L → e.store k = d.store k) :
    Inv M L w e c v :=
  h.of_eq hg (hk _ (by simp [master, budget]) (by simp [master, next]))
    (hk _ (by simp [current, budget]) (by simp [current, next]))
    (hk _ (by simp [counter, budget]) (by simp [counter, next]))
    (hk _ (by simp [aux, budget]) (by simp [aux, next]))
    (fun k => hk _ (by simp [budget]) (by simp [next]))

/-- Completeness of a round: if the counter does not overflow, every step of the step
relation from the current word is made by some branch of the round, which keeps the
invariant, sets the flag if the new word is not empty, and sets the bit if it is empty. -/
lemma body_complete (w : Word) (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v y : Word) (r : Glue) (h : Inv M L w d c v) (hs : d.state = glue M L r)
    (hcarry : BinaryCounter.carry v = false) (hstep : Step f (g w.length) w c y) :
    ∃ e, ChoiceLanguage.Exec w (space M g t w.length) (bodyCode M L) d e ∧
      e.state = glue M L ⟨!y.isEmpty, y.isEmpty, .leftEnd⟩ ∧
      Inv M L w e y (BinaryCounter.increment v) := by
  obtain ⟨e₁, h₁, hs₁, hinv₁⟩ := tick_spec M L w d c v r h hs
  obtain ⟨e₂, h₂, hs₂, hinv₂, hbud₂, hnext₂⟩ := prepare_spec M L w e₁ c _ hinv₁
  obtain ⟨e₃, hg, hdst, -, ⟨b, hb⟩, hk⟩ := guess_complete (inj := glue M L)
    (prj := readGlue M L) (bit := bit M) (fun _ => rfl) (budget_ne_next M L) w _ y.reverse e₂
    goGlue hs₂ rfl hinv₂.good (by simpa [hbud₂] using hstep.1)
    (by rw [hnext₂, hbud₂]; exact guess_lt_space w.length)
  rw [List.reverse_reverse, hnext₂, List.append_nil] at hdst
  obtain ⟨e₄, h₄, htrue, -⟩ := check_spec M L w e₃ c _ y _
    (inv_after_guess M L hinv₂ hg.good.2 hk) hb hdst hstep.1
  exact ⟨e₄, .seq (.det h₁) (.branch_false (by rw [hs₁]; exact hcarry)
    (.seq (.det h₂) (.seq hg (.det h₄)))), htrue hstep.2⟩

/-- Soundness of a round: every branch of the round either rejects, or the counter did not
overflow and the branch makes a step of the step relation from the current word, keeps the
invariant, sets the flag if the new word is not empty, and sets the bit if it is empty. -/
lemma body_sound (w : Word) (d e : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v : Word) (r : Glue) (h : Inv M L w d c v) (hs : d.state = glue M L r)
    (he : ChoiceLanguage.Exec w (space M g t w.length) (bodyCode M L) d e) :
    e.state = glue M L stopGlue ∨
      ∃ y, Step f (g w.length) w c y ∧ BinaryCounter.carry v = false ∧
        e.state = glue M L ⟨!y.isEmpty, y.isEmpty, .leftEnd⟩ ∧
        Inv M L w e y (BinaryCounter.increment v) := by
  obtain ⟨e₁, h₁, hs₁, hinv₁⟩ := tick_spec M L w d c v r h hs
  obtain ⟨e₂, h₂, hs₂, hinv₂, hbud₂, hnext₂⟩ := prepare_spec M L w e₁ c _ hinv₁
  cases he with
  | seq hfirst hrest =>
    obtain rfl := (ChoiceLanguage.det_exec_iff h₁).mp hfirst
    cases hrest with
    | branch_true ht hstop =>
      cases hstop with
      | det hd =>
        cases hd
        exact Or.inl rfl
    | branch_false ht hrest =>
      cases hrest with
      | seq hprep hrest =>
        obtain rfl := (ChoiceLanguage.det_exec_iff h₂).mp hprep
        cases hrest with
        | seq hg hcheck =>
          obtain ⟨ys, hys, hdst, -, ⟨b, hb⟩, hk⟩ := guess_sound (fun _ => rfl)
            (budget_ne_next M L) w _ (g w.length) _ _ goGlue hs₂ hinv₂.good hbud₂
            (by rw [hnext₂]; exact guess_lt_space w.length) hg
          rw [hnext₂, List.append_nil] at hdst
          obtain ⟨e₄, h₄, htrue, hfalse⟩ := check_spec M L w _ c _ ys _
            (inv_after_guess M L hinv₂ hg.good.2 hk) hb hdst hys
          obtain rfl := (ChoiceLanguage.det_exec_iff h₄).mp hcheck
          cases hf : f (pair w (c ++ true :: ys)) with
          | false => exact Or.inl (hfalse hf)
          | true =>
            refine Or.inr ⟨ys, ⟨hys, hf⟩, ?_, htrue hf⟩
            rw [hs₁] at ht
            exact ht

/-- Every branch of a round terminates. -/
lemma body_total (w : Word) (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v : Word) (r : Glue) (h : Inv M L w d c v) (hs : d.state = glue M L r) :
    ChoiceLanguage.Total w (space M g t w.length) (bodyCode M L) d := by
  obtain ⟨e₁, h₁, hs₁, hinv₁⟩ := tick_spec M L w d c v r h hs
  obtain ⟨e₂, h₂, hs₂, hinv₂, hbud₂, hnext₂⟩ := prepare_spec M L w e₁ c _ hinv₁
  refine ChoiceLanguage.total_det_seq h₁ ?_
  cases hc : BinaryCounter.carry v with
  | true =>
    exact .branch_true (by rw [hs₁]; exact hc) (.det (.assign e₁ _ h₁.good.2))
  | false =>
    refine .branch_false (by rw [hs₁]; exact hc) (ChoiceLanguage.total_det_seq h₂ (.seq
      (guess_totalT (fun _ => rfl) (budget_ne_next M L) w _ (g w.length) e₂ goGlue hs₂
        hinv₂.good hbud₂ (by rw [hnext₂]; exact guess_lt_space w.length)).total ?_))
    intro e₃ hg
    obtain ⟨ys, hys, hdst, -, ⟨b, hb⟩, hk⟩ := guess_sound (fun _ => rfl)
      (budget_ne_next M L) w _ (g w.length) _ _ goGlue hs₂ hinv₂.good hbud₂
      (by rw [hnext₂]; exact guess_lt_space w.length) hg
    rw [hnext₂, List.append_nil] at hdst
    obtain ⟨e₄, h₄, -, -⟩ := check_spec M L w _ c _ ys _
      (inv_after_guess M L hinv₂ hg.good.2 hk) hb hdst hys
    exact .det h₄

/-- Every branch of the loop terminates, from data that satisfy the invariant. -/
lemma loop_total (w : Word) : ∀ (n : ℕ)
    (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)) (c v : Word) (r : Glue),
    Inv M L w d c v → d.state = glue M L r →
    BinaryCounter.value v + n = 2 ^ (g w.length + 1) →
    ChoiceLanguage.Total w (space M g t w.length) (loopCode M L) d := by
  intro n
  induction n with
  | zero =>
    intro d c v r h _ hn
    have := BinaryCounter.value_lt v
    rw [h.counter_length] at this
    omega
  | succ n ih =>
    intro d c v r h hs hn
    cases hfl : r.flag with
    | false => exact .loop_false _ _ d h.good (by rw [hs]; exact hfl)
    | true =>
      refine .loop_true (by rw [hs]; exact hfl) (body_total M L w d c v r h hs) ?_
      intro e he
      rcases body_sound M L w d e c v r h hs he with hstop | ⟨y, -, hcarry, hse, hinv⟩
      · exact .loop_false _ _ e he.good.2 (by rw [hstop]; rfl)
      · exact ih e y _ _ hinv hse (by rw [Routines.value_increment hcarry]; omega)

/-- Soundness of the loop: an accepting branch from data that satisfy the invariant gives a
path of the step relation from the current word to the empty word. -/
lemma loop_sound (w : Word) : ∀ (n : ℕ)
    (d e : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)) (c v : Word) (b : Bool)
    (s : InputSymbol),
    Inv M L w d c v → d.state = glue M L ⟨true, b, s⟩ →
    BinaryCounter.value v + n = 2 ^ (g w.length + 1) →
    ChoiceLanguage.Exec w (space M g t w.length) (loopCode M L) d e →
    answer M L e.state = true → ∃ k, Wins (Step f (g w.length) w) k c := by
  intro n
  induction n with
  | zero =>
    intro d e c v b s h _ hn
    have := BinaryCounter.value_lt v
    rw [h.counter_length] at this
    omega
  | succ n ih =>
    intro d e c v b s h hs hn hloop hans
    obtain ⟨d', hbody, hrest⟩ := ChoiceLanguage.exec_loop_true hloop (by rw [hs]; rfl)
    rcases body_sound M L w d d' c v _ h hs hbody with hstop | ⟨y, hstep, hcarry, hse, hinv⟩
    · obtain rfl := Routines.loop_stop hrest (by rw [hstop]; rfl)
      rw [hstop] at hans
      exact absurd hans (by simp [answer, readGlue_glue, stopGlue])
    · cases y with
      | nil => exact ⟨1, .last hstep⟩
      | cons a y =>
        obtain ⟨k, hk⟩ := ih d' e (a :: y) _ _ _ hinv hse
          (by rw [Routines.value_increment hcarry]; omega) hrest hans
        exact ⟨k + 1, .step hstep (by simp) hk⟩

/-- Completeness of the loop: a path of the step relation from the current word to the empty
word, with as many steps as the counter still allows, gives an accepting branch. -/
lemma loop_complete (w : Word) {k : ℕ} {c : Word} (hw : Wins (Step f (g w.length) w) k c) :
    ∀ (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)) (v : Word) (b : Bool)
      (s : InputSymbol),
    Inv M L w d c v → d.state = glue M L ⟨true, b, s⟩ →
    BinaryCounter.value v + k < 2 ^ (g w.length + 1) →
    ∃ e, ChoiceLanguage.Exec w (space M g t w.length) (loopCode M L) d e ∧
      answer M L e.state = true := by
  induction hw with
  | last hstep =>
    intro d v b s h hs hk
    obtain ⟨e, he, hse, -⟩ := body_complete M L w d _ v [] _ h hs
      (Routines.carry_eq_false (by rw [h.counter_length]; exact hk)) hstep
    exact ⟨e, .loop_true (by rw [hs]; rfl) he
      (.loop_false _ _ e he.good.2 (by rw [hse]; rfl)), by rw [hse]; rfl⟩
  | @step c y k hstep hy _ ih =>
    intro d v b s h hs hk
    have hcarry : BinaryCounter.carry v = false :=
      Routines.carry_eq_false (by rw [h.counter_length]; omega)
    obtain ⟨a, y, rfl⟩ := List.exists_cons_of_ne_nil hy
    obtain ⟨e₁, he, hse, hinv⟩ := body_complete M L w d _ v (a :: y) _ h hs hcarry hstep
    obtain ⟨e, hloop, hans⟩ := ih e₁ _ _ _ hinv hse (by rw [Routines.value_increment hcarry]; omega)
    exact ⟨e, .loop_true (by rw [hs]; rfl) he hloop, hans⟩

-- adapted from lax-434930 (Apache-2.0)
/-- Every branch of the walk machine terminates, with all stacks below `space`. -/
lemma total (w : Word) :
    ChoiceLanguage.Total w (space M g t w.length) (fullCode M L) (start M L) := by
  obtain ⟨d, hd, hs, hinv⟩ := init_spec M L w
  exact ChoiceLanguage.total_det_seq hd (loop_total M L w (2 ^ (g w.length + 1)) d _ _ _ hinv
    hs (by rw [Routines.value_replicate_false]; omega))

-- adapted from lax-434930 (Apache-2.0)
/-- The walk machine has an accepting branch on `w` exactly if a path of the step relation,
of at least one step, leaves the empty word and first returns to it at its end. -/
lemma acceptance (w : Word) :
    (∃ e, ChoiceLanguage.Exec w (space M g t w.length) (fullCode M L) (start M L) e ∧
      answer M L e.state = true) ↔ ∃ k, Wins (Step f (g w.length) w) k [] := by
  obtain ⟨d, hd, hs, hinv⟩ := init_spec M L w
  constructor
  · rintro ⟨e, he, ha⟩
    cases he with
    | seq hfirst hrest =>
      obtain rfl := (ChoiceLanguage.det_exec_iff hd).mp hfirst
      exact loop_sound M L w (2 ^ (g w.length + 1)) _ e _ _ _ _ hinv hs
        (by rw [Routines.value_replicate_false]; omega) hrest ha
  · rintro ⟨k, hk⟩
    obtain ⟨k', hk', hw⟩ := hk.shorten (g := g w.length) (fun _ _ h => h.1)
    obtain ⟨e, he, ha⟩ := loop_complete M L w hw d _ _ _ hinv hs
      (by rw [Routines.value_replicate_false]; omega)
    exact ⟨e, .seq (.det hd) he, ha⟩

include L in
/-- The machine of the walk program decides the language of the inputs `w` with a path of
the step relation, of at least one step, that leaves the empty word and first returns to it
at its end, and its work head stays below `space`. -/
theorem nspace [∀ k, Fintype (M.tm.Γ k)] :
    {w : Word | ∃ k, Wins (Step f (g w.length) w) k []} ∈ NSPACE (space M g t) :=
  ChoiceLanguage.nspace_of_execution (fullCode M L) (layoutState M L L.start) (answer M L)
    (space M g t) (fun n => Nat.zero_lt_of_lt (layout_lt_space n)) _ (total M L)
    (acceptance M L)

variable (g t) in
/-- The space of the walk machine is polynomial in the length of the input, the bound of the
layout and the time of the layout. -/
lemma space_le : ∃ q : Polynomial ℕ, ∀ n, space M g t n ≤ q.eval (n + g n + t n) := by
  refine ⟨Polynomial.C 3 * Polynomial.X + Polynomial.C (TM2Bounds.factor M.tm) *
    M.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) + Polynomial.C 5,
    fun n => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n + g n + t n := ⟨_, rfl⟩
  have hT : M.time.eval (2 * n + 2 * g n + 2) ≤ M.time.eval (2 * m + 2) :=
    PolynomialComposition.eval_mono M.time (by omega)
  have h := Nat.mul_le_mul_left (TM2Bounds.factor M.tm) hT
  rw [← hm]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  unfold space
  omega

end WalkMachine

end

end Lax238815Proofs.SpaceBridge
