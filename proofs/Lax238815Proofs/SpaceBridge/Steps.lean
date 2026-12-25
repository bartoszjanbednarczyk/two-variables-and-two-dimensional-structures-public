import Lax238815Proofs.SpaceBridge.Program
import Lax434930Proofs.Certificates
import Lax434930Proofs.PolynomialComposition

/-!
# The phases of the walk machine

Every deterministic phase of the walk machine has an execution, described here by its effect
on the invariant of the loop: the first phase establishes the invariant, the tick increments
the counter, the preparation refills the budget, and the check runs the verifier on the pair
of the input and the two words and, if the verifier accepts, makes the guessed word the
current word. The run of the verifier follows `InclusionAux/CertificateVerification.lean` of
lax-434930 (Apache-2.0).
-/

namespace Lax238815Proofs.SpaceBridge

open Turing Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.Certificates
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux Lax434930Proofs.InclusionAux.ChoiceProofs
open Lax238815Proofs.TimeBridge

noncomputable section

namespace WalkMachine

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Word → Bool} (M : TM2ComputableInPolyTime id Computability.encodeBool f)
variable {g t : ℕ → ℕ} (L : Layout g t)

variable {M} in
/-- The time of the layout is below the bound on the stacks. -/
lemma layout_lt_space (n : ℕ) : t n < space M g t n := by
  unfold space
  omega

-- adapted from lax-434930 (Apache-2.0)
/-- The first phase runs from the start data to data that satisfy the invariant with the
empty current word and the counter zero, with the flag of the loop set. -/
lemma init_spec (w : Word) :
    ∃ d, Exec w (space M g t w.length) (initCode M L) (start M L) d ∧
      d.state = glue M L goGlue ∧
      Inv M L w d [] (List.replicate (g w.length + 1) false) := by
  have hlt := layout_lt_space (M := M) (g := g) (t := t) w.length
  obtain ⟨e, he, hout⟩ := L.spec w _ hlt
  have hemb := CommandEmbedding.execution (layoutKeys M L) (fun _ : Unit => bit M false)
    (fun _ => ()) (layoutState M L) (readLayout M L) (fun _ => rfl) (fun _ => rfl)
    (fun _ => []) w _ (fun j _ => by simpa using Nat.zero_lt_of_lt hlt) he.exec
  have hstart : CommandEmbedding.data (layoutKeys M L) (fun _ : Unit => bit M false)
      (layoutState M L) (fun _ => []) ⟨L.start, 0, fun _ => []⟩ = start M L := by
    simp only [CommandEmbedding.data, start]
    congr 1
    funext j
    cases j <;> rfl
  rw [hstart] at hemb
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = CommandEmbedding.data (layoutKeys M L)
    (fun _ : Unit => bit M false) (layoutState M L) (fun _ => []) e := ⟨_, rfl⟩
  rw [← hd₁] at hemb
  have hm₁ : d₁.store (master M L) = List.replicate (g w.length) (bit M false) := by
    rw [hd₁]
    change CommandEmbedding.store (layoutKeys M L) (fun _ : Unit => bit M false) e.store
      (fun _ => []) ((layoutKeys M L).key L.out) = _
    rw [CommandEmbedding.store_key, hout]
    simp
  have hr₁ : ∀ j : M.tm.K ⊕ Slot, d₁.store (.inr j) = [] := fun _ => by rw [hd₁]; rfl
  obtain ⟨d₂, h₂, -, -, hdst₂, hk₂⟩ := Routines.copy_spec w _ (master M L) (counter M L) (aux M L)
    (by simp [master, counter]) (by simp [master, aux]) (by simp [counter, aux]) d₁
    hemb.good.2 (hr₁ _)
  obtain ⟨d₃, h₃, -, -, hdst₃, hk₃⟩ := Routines.push_spec w _ (counter M L) (bit M false) d₂
    h₂.good.2 (by
      rw [hdst₂, hm₁, List.length_replicate]
      have := h₂.good.2.2 (counter M L)
      rw [hdst₂, hm₁, List.length_replicate] at this
      unfold space at this ⊢
      omega)
  obtain ⟨d₄, h₄, hs₄, -, hst₄⟩ := Routines.assign_spec w _ (fun _ => glue M L goGlue) d₃ h₃.good.2
  have hne₁ : ∀ k : M.tm.K, (.inr (.inl k) : Key M L) ≠ counter M L := fun k => by
    simp [counter]
  refine ⟨d₄, .seq hemb (.seq h₂ (.seq h₃ h₄)), hs₄, ⟨h₄.good.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hst₄, hk₃ _ (by simp [master, counter]), hk₂ _ (by simp [master, counter]), hm₁]
  · rw [hst₄, hk₃ _ (by simp [current, counter]), hk₂ _ (by simp [current, counter])]
    exact hr₁ _
  · rw [hst₄, hdst₃, hdst₂, hm₁]
    simp [List.replicate_succ]
  · rw [hst₄, hk₃ _ (by simp [aux, counter]), hk₂ _ (by simp [aux, counter])]
    exact hr₁ _
  · intro k
    rw [hst₄, hk₃ _ (hne₁ k), hk₂ _ (hne₁ k)]
    exact hr₁ _
  · simp
  · simp

/-- The tick increments the counter and keeps the invariant; afterwards the flag tells
whether the counter overflowed. -/
lemma tick_spec (w : Word) (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v : Word) (r : Glue) (h : Inv M L w d c v) (hs : d.state = glue M L r) :
    ∃ e, Exec w (space M g t w.length) (tickCode M L) d e ∧
      e.state = glue M L ⟨BinaryCounter.carry v, r.bit, r.sym⟩ ∧
      Inv M L w e c (BinaryCounter.increment v) := by
  obtain ⟨e, he, hse, -, hsrc, hk⟩ := Routines.counter_spec w _ (counter M L) (aux M L)
    (by simp [counter, aux]) (bit M) (readBit M) (readBit_bit M) v d h.good h.counter_eq
    h.aux_eq
  refine ⟨e, he, by rw [hse, hs]; rfl, ⟨he.good.2, ?_, ?_, hsrc, ?_, ?_, h.current_le, ?_⟩⟩
  · rw [hk _ (by simp [master, counter]), h.master_eq]
  · rw [hk _ (by simp [current, counter]), h.current_eq]
  · rw [hk _ (by simp [aux, counter]), h.aux_eq]
  · intro k
    rw [hk _ (by simp [counter])]
    exact h.verifier_eq k
  · rw [BinaryCounter.increment_length, h.counter_length]

/-- The preparation keeps the invariant, puts `g(|w|)` symbols on the budget, empties the
stack of the guessed word and sets the flag of the guessing loop. -/
lemma prepare_spec (w : Word) (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v : Word) (h : Inv M L w d c v) :
    ∃ e, Exec w (space M g t w.length) (prepareCode M L) d e ∧
      e.state = glue M L goGlue ∧ Inv M L w e c v ∧
      (e.store (budget M L)).length = g w.length ∧ e.store (next M L) = [] := by
  obtain ⟨e₁, h₁, -, -, hdst₁, hk₁⟩ := Routines.copy_spec w _ (master M L) (budget M L) (aux M L)
    (by simp [master, budget]) (by simp [master, aux]) (by simp [budget, aux]) d h.good
    h.aux_eq
  obtain ⟨e₂, h₂, -, -, hsrc₂, hk₂⟩ := Routines.clear_spec w _ (next M L) e₁ h₁.good.2
  obtain ⟨e₃, h₃, hs₃, -, hst₃⟩ := Routines.assign_spec w _ (fun _ => glue M L goGlue) e₂ h₂.good.2
  have hframe : ∀ k, k ≠ budget M L → k ≠ next M L → e₃.store k = d.store k := fun k hb hn => by
    rw [hst₃, hk₂ k hn, hk₁ k hb]
  refine ⟨e₃, .seq h₁ (.seq h₂ h₃), hs₃, h.of_eq h₃.good.2 ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · exact hframe _ (by simp [master, budget]) (by simp [master, next])
  · exact hframe _ (by simp [current, budget]) (by simp [current, next])
  · exact hframe _ (by simp [counter, budget]) (by simp [counter, next])
  · exact hframe _ (by simp [aux, budget]) (by simp [aux, next])
  · exact fun k => hframe _ (by simp [budget]) (by simp [next])
  · rw [hst₃, hk₂ _ (by simp [budget, next]), hdst₁, h.master_eq, List.length_replicate]
  · rw [hst₃, hsrc₂]

/-- In the final configuration of the verifier, all stacks but the output stack are empty. -/
private lemma final_stack_other (b : Bool) (k : M.tm.K) (hk : k ≠ M.tm.k₁) :
    (VerifierRoutine.finalCfg M b).stk k = [] := by
  simp [VerifierRoutine.finalCfg, HomogeneousStacks.cfg, HomogeneousStacks.encodedStore,
    haltList, hk]

-- adapted from lax-434930 (Apache-2.0)
/-- The verifier phase, started with the word `xs` on the input stack of the verifier and
nothing on its other stacks, ends with the value of `f` at `xs` in the flag and with all
stacks of the verifier empty; it changes no other stack. -/
lemma verify_spec (w xs : Word) (bound : ℕ)
    (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)) (hd : Good w bound d)
    (hin : d.store (verifierInput M L) = xs.map (bit M))
    (hrest : ∀ k : M.tm.K, k ≠ M.tm.k₀ → d.store (.inr (.inl k)) = [])
    (hb : xs.length + TM2Bounds.factor M.tm * M.time.eval xs.length < bound) :
    ∃ e, Exec w bound (verifyCode M L) d e ∧
      e.state = glue M L ⟨f xs, false, .leftEnd⟩ ∧
      (∀ k : M.tm.K, e.store (.inr (.inl k)) = []) ∧
      (∀ k : L.K, e.store (.inl k) = d.store (.inl k)) ∧
      ∀ x : Slot, e.store (.inr (.inr x)) = d.store (.inr (.inr x)) := by
  have hstk : ∀ k, d.store ((verifierKeys M L).key k) =
      (VerifierRoutine.initial M xs).stk k := by
    intro k
    rw [VerifierRoutine.initial_stack]
    by_cases hk : k = M.tm.k₀
    · subst hk
      rw [if_pos rfl]
      exact hin
    · rw [if_neg hk]
      exact hrest k hk
  have hpoint := VerifierRoutine.point_initial M (verifierKeys M L) (verifierState M L) xs d
    hstk
  have h₁ : Exec w bound
      (.assign (fun _ => verifierState M L (VerifierRoutine.initialControl M))) d
      (assigned d (verifierState M L (VerifierRoutine.initialControl M))) := .assign d _ hd
  have h₂ := VerifierRoutine.execution M (verifierKeys M L) (verifierState M L)
    (readVerifier M L) (fun _ => rfl) d.store w xs bound d.inputHead hd.1
    (fun j _ => hd.2 j) hb
  rw [hpoint] at h₂
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = VerifierRoutine.point M (verifierKeys M L) (verifierState M L)
    d.store (VerifierRoutine.finalCfg M (f xs)) d.inputHead := ⟨_, rfl⟩
  rw [← he₂] at h₂
  have hout : e₂.store (output M L) = [VerifierRoutine.outputSymbol M (f xs)] := by
    rw [he₂]
    exact VerifierRoutine.point_output M (verifierKeys M L) (verifierState M L) d.store
      (f xs) d.inputHead
  have hother : ∀ k : M.tm.K, k ≠ M.tm.k₁ → e₂.store (.inr (.inl k)) = [] := by
    intro k hk
    rw [he₂]
    change CommandEmbedding.store (verifierKeys M L) id (VerifierRoutine.finalCfg M (f xs)).stk
      d.store ((verifierKeys M L).key k) = []
    rw [CommandEmbedding.store_key, final_stack_other M (f xs) k hk]
    rfl
  obtain ⟨e, h₃, hs, -, hsrc, hk⟩ := Routines.pop_spec w bound (output M L) (fun _ v => glue M L
    ⟨(v.map (VerifierRoutine.outputRead M)).getD false, false, .leftEnd⟩) e₂ h₂.good.2
  refine ⟨e, .seq h₁ (.seq h₂ h₃), ?_, ?_, ?_, ?_⟩
  · rw [hs, hout]
    simp
  · intro k
    by_cases hk₁ : k = M.tm.k₁
    · subst hk₁
      change e.store (output M L) = []
      rw [hsrc, hout]
      rfl
    · rw [hk _ (by simp [output, hk₁])]
      exact hother k hk₁
  · intro k
    rw [hk _ (by simp [output]), he₂]
    rfl
  · intro x
    rw [hk _ (by simp [output]), he₂]
    rfl

-- adapted from lax-434930 (Apache-2.0)
/-- The length of the pair of an input with a current word and a guessed word. -/
private lemma pair_le (w c y : Word) (hc : c.length ≤ g w.length) (hy : y.length ≤ g w.length) :
    (pair w (c ++ true :: y)).length ≤ 2 * w.length + 2 * g w.length + 2 := by
  rw [Lax434930Proofs.Certificates.pair_length]
  simp only [List.length_append, List.length_cons]
  omega

/-- The check, started with the guessed word `y` on its stack, runs the verifier on the pair
of the input and `c ++ true :: y`. If the verifier accepts, `y` becomes the current word, the
flag is set exactly if `y` is not empty and the bit exactly if it is empty. If the verifier
rejects, neither is set. -/
lemma check_spec (w : Word) (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v y : Word) (r : Glue) (h : Inv M L w d c v) (hs : d.state = glue M L r)
    (hnext : d.store (next M L) = y.map (bit M)) (hy : y.length ≤ g w.length) :
    ∃ e, Exec w (space M g t w.length) (checkCode M L) d e ∧
      (f (pair w (c ++ true :: y)) = true →
        e.state = glue M L ⟨!y.isEmpty, y.isEmpty, .leftEnd⟩ ∧ Inv M L w e y v) ∧
      (f (pair w (c ++ true :: y)) = false → e.state = glue M L stopGlue) := by
  have hc := h.current_le
  have hpl := pair_le w c y hc hy
  have hpt := Nat.mul_le_mul_left (TM2Bounds.factor M.tm)
    (PolynomialComposition.eval_mono M.time hpl)
  -- the guessed word, the separator and the current word on the input stack of the verifier
  obtain ⟨e₁, h₁, hs₁, -, hdst₁, hk₁⟩ := Routines.copy_spec w _ (next M L) (verifierInput M L)
    (aux M L) (by simp [next, verifierInput]) (by simp [next, aux])
    (by simp [verifierInput, aux]) d h.good h.aux_eq
  obtain ⟨e₂, h₂, hs₂, -, hdst₂, hk₂⟩ := Routines.push_spec w _ (verifierInput M L) (bit M true) e₁
    h₁.good.2 (by
      rw [hdst₁, hnext, List.length_map]
      unfold space
      omega)
  obtain ⟨e₃, h₃, hs₃, -, hdst₃, hk₃⟩ := Routines.copyAppend_spec w _ (current M L)
    (verifierInput M L) (aux M L) (by simp [current, verifierInput]) (by simp [current, aux])
    (by simp [verifierInput, aux]) e₂ h₂.good.2
    (by rw [hk₂ _ (by simp [aux, verifierInput]), hk₁ _ (by simp [aux, verifierInput]),
      h.aux_eq])
    (by
      rw [hk₂ _ (by simp [current, verifierInput]), hk₁ _ (by simp [current, verifierInput]),
        h.current_eq, hdst₂, hdst₁, hnext]
      simp only [List.length_map, List.length_cons]
      unfold space
      omega)
  have hin₃ : e₃.store (verifierInput M L) = (c ++ true :: y).map (bit M) := by
    rw [hdst₃, hdst₂, hdst₁, hnext, hk₂ _ (by simp [current, verifierInput]),
      hk₁ _ (by simp [current, verifierInput]), h.current_eq]
    simp
  have hst₃ : e₃.state = glue M L r := by rw [hs₃, hs₂, hs₁, hs]; rfl
  -- the pair with the input
  obtain ⟨e₄, h₄, -, -, hdst₄, hk₄⟩ := pair_spec (inj := glue M L) (prj := readGlue M L)
    (dst := verifierInput M L) (bit := bit M) (fun _ => rfl) w _ e₃ r hst₃ h₃.good.2 (by
      rw [hin₃]
      simp only [List.length_map, List.length_append, List.length_cons]
      unfold space
      omega)
  have hin₄ : e₄.store (verifierInput M L) = (pair w (c ++ true :: y)).map (bit M) := by
    rw [hdst₄, hin₃, InputPairBuilder.prefix_pair]
  have hframe : ∀ k, k ≠ verifierInput M L → e₄.store k = d.store k := fun k hk => by
    rw [hk₄ k hk, hk₃ k hk, hk₂ k hk, hk₁ k hk]
  -- the verifier
  obtain ⟨e₅, h₅, hs₅, hv₅, hl₅, hx₅⟩ := verify_spec M L w (pair w (c ++ true :: y)) _ e₄
    h₄.good.2 hin₄
    (fun k hk => by rw [hframe _ (by simp [verifierInput, hk])]; exact h.verifier_eq k)
    (by unfold space; omega)
  have hslot : ∀ x : Slot, e₅.store (.inr (.inr x)) = d.store (.inr (.inr x)) := fun x => by
    rw [hx₅ x, hframe _ (by simp [verifierInput])]
  have hlay : ∀ k : L.K, e₅.store (.inl k) = d.store (.inl k) := fun k => by
    rw [hl₅ k, hframe _ (by simp [verifierInput])]
  cases hf : f (pair w (c ++ true :: y)) with
  | false =>
    rw [hf] at hs₅
    refine ⟨e₅, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄.exec (.seq h₅
      (.branch_false (by rw [hs₅]; rfl) (.skip _ h₅.good.2)))))), fun hc => by simp at hc,
      fun _ => hs₅⟩
  | true =>
    rw [hf] at hs₅
    obtain ⟨e₆, h₆, -, -, hdst₆, hk₆⟩ := Routines.copy_spec w _ (next M L) (current M L) (aux M L)
      (by simp [next, current]) (by simp [next, aux]) (by simp [current, aux]) e₅ h₅.good.2
      ((hslot .aux).trans h.aux_eq)
    obtain ⟨e₇, h₇, hs₇, -, -, hk₇⟩ := Routines.pop_spec w _ (next M L)
      (fun _ v => glue M L ⟨v.isSome, !v.isSome, .leftEnd⟩) e₆ h₆.good.2
    have hnext₆ : e₆.store (next M L) = y.map (bit M) := by
      rw [hk₆ _ (by simp [next, current])]
      exact (hslot .next).trans hnext
    refine ⟨e₇, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄.exec (.seq h₅
      (.branch_true (by rw [hs₅]; rfl) (.seq h₆ h₇)))))), fun _ => ⟨?_, ?_⟩,
      fun hc => by simp at hc⟩
    · rw [hs₇, hnext₆]
      cases y <;> rfl
    · refine ⟨h₇.good.2, ?_, ?_, ?_, ?_, ?_, hy, h.counter_length⟩
      · rw [hk₇ _ (by simp [master, next]), hk₆ _ (by simp [master, current])]
        exact (hlay L.out).trans h.master_eq
      · rw [hk₇ _ (by simp [current, next]), hdst₆]
        exact (hslot .next).trans hnext
      · rw [hk₇ _ (by simp [counter, next]), hk₆ _ (by simp [counter, current])]
        exact (hslot .counter).trans h.counter_eq
      · rw [hk₇ _ (by simp [aux, next]), hk₆ _ (by simp [aux, current])]
        exact (hslot .aux).trans h.aux_eq
      · intro k
        rw [hk₇ _ (by simp [next]), hk₆ _ (by simp [current])]
        exact hv₅ k

end WalkMachine

end

end Lax238815Proofs.SpaceBridge
