import Lax238815Proofs.TimeBridge.Verifier
import Lax434930Proofs.Certificates
import Lax434930Proofs.PolynomialComposition

/-!
# The certificate machine with a time bound

Given a layout of a bound `g` and a polynomial-time machine with stacks that computes a
Boolean function `f` of words, we assemble a nondeterministic stack program that decides the
language of the words `w` having a certificate `c` of length at most `g(|w|)` with
`f (pair w c) = true`. The program lays out `g(|w|)` symbols, guesses a word that is at most
that long, pairs the input with it, runs the machine on the pair, and answers with its
output. We count the instructions of every phase, bound the stacks, and conclude with the
time theorem for compiled programs. The assembly is adapted from
`InclusionAux/CertificateMachine.lean`, `CertificateVerification.lean` and
`NPPolynomialSpace.lean` of lax-434930 (Apache-2.0): the maps of stacks and states and the
first phase follow the first file, the last phase the second, and the program with its
termination and acceptance the third.
-/

namespace Lax238815Proofs.TimeBridge

open Turing Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.Certificates
open Lax238815.DecisionProblems
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux Lax434930Proofs.InclusionAux.ChoiceProofs
open scoped Classical

noncomputable section

namespace CertificateMachine

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Word → Bool} (M : TM2ComputableInPolyTime id Computability.encodeBool f)
variable {g t : ℕ → ℕ} (L : Layout g t)

/-- The stacks: those of the layout and those of the verifier. -/
abbrev Key := L.K ⊕ M.tm.K

/-- The states: those of the layout, those of the verifier, and the registers of the glue
code. -/
abbrev State := L.σ ⊕ (VerifierRoutine.Control M ⊕ Glue)

-- adapted from lax-434930 (Apache-2.0)
/-- The stacks of the layout among all stacks. -/
def layoutKeys : CommandEmbedding.KeyMap L.K (Key M L) where
  key := Sum.inl
  read := fun j => match j with | .inl k => some k | .inr _ => none
  read_key _ := rfl
  key_read j k h := by cases j <;> simp_all

-- adapted from lax-434930 (Apache-2.0)
/-- The stacks of the verifier among all stacks. -/
def verifierKeys : CommandEmbedding.KeyMap M.tm.K (Key M L) where
  key := Sum.inr
  read := fun j => match j with | .inl _ => none | .inr k => some k
  read_key _ := rfl
  key_read j k h := by cases j <;> simp_all

-- adapted from lax-434930 (Apache-2.0)
/-- A state of the layout as a state of the program. -/
def layoutState (s : L.σ) : State M L := .inl s

-- adapted from lax-434930 (Apache-2.0)
/-- The state of the layout inside a state of the program. -/
def readLayout : State M L → L.σ
  | .inl s => s
  | .inr _ => L.start

-- adapted from lax-434930 (Apache-2.0)
/-- A state of the verifier as a state of the program. -/
def verifierState (s : VerifierRoutine.Control M) : State M L := .inr (.inl s)

-- adapted from lax-434930 (Apache-2.0)
/-- The state of the verifier inside a state of the program. -/
def readVerifier : State M L → VerifierRoutine.Control M
  | .inr (.inl s) => s
  | _ => VerifierRoutine.initialControl M

/-- The registers of the glue code as a state of the program. -/
def glue (r : Glue) : State M L := .inr (.inr r)

/-- The registers of the glue code inside a state of the program. -/
def readGlue : State M L → Glue
  | .inr (.inr r) => r
  | _ => ⟨false, false, .leftEnd⟩

/-- The symbol that stands on the budget stack for the symbol that the layout writes. -/
def budgetSymbol : VerifierRoutine.Alphabet M := VerifierRoutine.inputSymbol M false

/-- The stack that holds the budget of the guessing loop. -/
def budget : Key M L := .inl L.out

/-- The input stack of the verifier. -/
def verifierInput : Key M L := .inr M.tm.k₀

-- adapted from lax-434930 (Apache-2.0)
/-- The output stack of the verifier. -/
def output : Key M L := .inr M.tm.k₁

/-- The registers at the start of the guessing loop: the flag is set. -/
def startGlue : Glue := ⟨true, false, .leftEnd⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The first phase: lay out the budget, and set the flag of the guessing loop. -/
def prefixCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (CommandEmbedding.command (layoutKeys M L) (fun _ : Unit => budgetSymbol M) (fun _ => ())
      (layoutState M L) (readLayout M L) L.code)
    (.assign (fun _ => glue M L startGlue))

-- adapted from lax-434930 (Apache-2.0)
/-- The last phase: pair the input with the guessed word, run the verifier on the pair, and
store its output bit. -/
def suffixCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (pairCode (glue M L) (readGlue M L) (verifierInput M L) (VerifierRoutine.inputSymbol M))
    (.seq (.assign (fun _ => verifierState M L (VerifierRoutine.initialControl M)))
      (.seq (VerifierRoutine.code M (verifierKeys M L) (verifierState M L) (readVerifier M L))
        (.pop (fun _ => output M L) (fun _ v => glue M L
          ⟨false, (v.map (VerifierRoutine.outputRead M)).getD false, .leftEnd⟩))))

-- adapted from lax-434930 (Apache-2.0)
/-- The certificate program: lay out the budget, guess a word, and verify. -/
def fullCode : ChoiceLanguage.Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (.det (prefixCode M L))
    (.seq (guessCode (glue M L) (readGlue M L) (budget M L) (verifierInput M L)
        (VerifierRoutine.inputSymbol M))
      (.det (suffixCode M L)))

/-- The data at the start of the certificate program. -/
def start : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  ⟨layoutState M L L.start, 0, fun _ => []⟩

/-- The answer of the certificate program: the bit stored by the last phase. -/
def answer (s : State M L) : Bool := (readGlue M L s).bit

/-- The bound on the stacks on inputs of length `n`: the time of the layout, the length of
the longest pair, and the space of the verifier on it. -/
def space (g t : ℕ → ℕ) (n : ℕ) : ℕ :=
  t n + (2 * n + g n + 2) + TM2Bounds.factor M.tm * M.time.eval (2 * n + g n + 1) + 1

/-- The number of instructions of the last phase on inputs of length `n`. -/
def suffixCost (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  14 * n + M.time.eval (2 * n + g n + 1) * roundCost M + 19

/-- The number of instructions of a branch of the certificate program on inputs of length
`n`. -/
def steps (g t : ℕ → ℕ) (n : ℕ) : ℕ :=
  (t n + 2) + ((g n + 1) * 10 + suffixCost M g n + 1) + 1

/-- The budget and the input stack of the verifier are different stacks. -/
private lemma budget_ne_verifierInput : budget M L ≠ verifierInput M L := by
  simp [budget, verifierInput]

-- adapted from lax-434930 (Apache-2.0)
/-- The first phase executes two instructions more than the layout, and leaves `g(|w|)`
symbols on the budget and nothing on the stacks of the verifier. -/
lemma prefix_spec (w : Word) (bound : ℕ) (hb : t w.length < bound) :
    ∃ d, ExecT w bound (prefixCode M L) (start M L) d (t w.length + 2) ∧
      d.state = glue M L startGlue ∧ (d.store (budget M L)).length = g w.length ∧
      ∀ k : M.tm.K, d.store (.inr k) = [] := by
  obtain ⟨e, he, hout⟩ := L.spec w bound hb
  have hemb := embed_execT (layoutKeys M L) (fun _ : Unit => budgetSymbol M) (fun _ => ())
    (layoutState M L) (readLayout M L) (fun _ => rfl) (fun _ => rfl) (fun _ => []) w bound
    (fun j _ => by simpa using Nat.zero_lt_of_lt hb) he
  have hstart : CommandEmbedding.data (layoutKeys M L) (fun _ : Unit => budgetSymbol M)
      (layoutState M L) (fun _ => []) ⟨L.start, 0, fun _ => []⟩ = start M L := by
    simp only [CommandEmbedding.data, start]
    congr 1
    funext j
    cases j <;> rfl
  rw [hstart] at hemb
  refine ⟨_, ExecT.seq' hemb (.assign _ _ hemb.good.2) le_rfl, rfl, ?_, fun k => rfl⟩
  change (CommandEmbedding.store (layoutKeys M L) (fun _ : Unit => budgetSymbol M) e.store
    (fun _ => []) ((layoutKeys M L).key L.out)).length = g w.length
  rw [CommandEmbedding.store_key, hout]
  simp

-- adapted from lax-434930 (Apache-2.0)
/-- The last phase, started with the word `ys` on the input stack of the verifier and
nothing on its other stacks, executes `14 * |w| + 19` instructions and those of the verifier
on the pair of the input and `ys`, and answers with the value of `f` on that pair. -/
lemma suffix_spec (w : Word) (bound : ℕ) (ys : Word)
    (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)) (r : Glue)
    (hd : Good w bound d) (hs : d.state = glue M L r)
    (hinput : d.store (verifierInput M L) = ys.map (VerifierRoutine.inputSymbol M))
    (hrest : ∀ k : M.tm.K, k ≠ M.tm.k₀ → d.store (.inr k) = [])
    (hb₁ : ys.length + 2 * w.length + 2 < bound)
    (hb₂ : (pair w ys).length +
      TM2Bounds.factor M.tm * M.time.eval (pair w ys).length < bound) :
    ∃ e, ExecT w bound (suffixCode M L) d e
        (14 * w.length + M.time.eval (pair w ys).length * roundCost M + 19) ∧
      answer M L e.state = f (pair w ys) := by
  obtain ⟨e₁, h₁, -, -, hdst, hframe⟩ :=
    pair_spec (inj := glue M L) (prj := readGlue M L) (dst := verifierInput M L)
      (bit := VerifierRoutine.inputSymbol M) (fun _ => rfl) w bound d r hs hd
      (by rw [hinput]; simpa using hb₁)
  have hstk : ∀ k, e₁.store ((verifierKeys M L).key k) =
      (VerifierRoutine.initial M (pair w ys)).stk k := by
    intro k
    rw [VerifierRoutine.initial_stack]
    by_cases hk : k = M.tm.k₀
    · subst hk
      rw [if_pos rfl]
      change e₁.store (verifierInput M L) = _
      rw [hdst, hinput, InputPairBuilder.prefix_pair]
    · rw [if_neg hk]
      change e₁.store (.inr k) = []
      rw [hframe _ (by simp [verifierInput, hk]), hrest k hk]
  have hpoint := VerifierRoutine.point_initial M (verifierKeys M L) (verifierState M L)
    (pair w ys) e₁ hstk
  have h₂ : ExecT w bound
      (.assign (fun _ => verifierState M L (VerifierRoutine.initialControl M))) e₁
      (assigned e₁ (verifierState M L (VerifierRoutine.initialControl M))) 1 :=
    .assign e₁ _ h₁.good.2
  have h₃ := verifier_execT M (verifierKeys M L) (verifierState M L) (readVerifier M L)
    (fun _ => rfl) e₁.store w (pair w ys) bound e₁.inputHead h₁.good.2.1
    (fun j _ => h₁.good.2.2 j) hb₂
  rw [hpoint] at h₃
  have h₄ := ExecT.pop _ (fun _ => output M L) (fun _ v => glue M L
    ⟨false, (v.map (VerifierRoutine.outputRead M)).getD false, .leftEnd⟩) h₃.good.2
  refine ⟨_, (ExecT.seq h₁ (.seq h₂ (.seq h₃ h₄))).weaken (by omega), ?_⟩
  change (readGlue M L (glue M L ⟨false,
    (((VerifierRoutine.point M (verifierKeys M L) (verifierState M L) e₁.store
      (VerifierRoutine.finalCfg M (f (pair w ys))) e₁.inputHead).store
        ((verifierKeys M L).key M.tm.k₁)).head?.map (VerifierRoutine.outputRead M)).getD false,
    .leftEnd⟩)).bit = f (pair w ys)
  rw [VerifierRoutine.point_output]
  simp [readGlue, glue]

variable {M} in
/-- The time of the layout is below the bound on the stacks. -/
private lemma layout_lt_space (n : ℕ) : t n < space M g t n := by
  unfold space
  omega

-- adapted from lax-434930 (Apache-2.0)
/-- The length of the pair of an input of length `n` and a word of length at most `g n`. -/
private lemma pair_le (w ys : Word) (hys : ys.length ≤ g w.length) :
    (pair w ys).length ≤ 2 * w.length + g w.length + 1 := by
  rw [Lax434930Proofs.Certificates.pair_length]
  omega

variable {M} in
-- adapted from lax-434930 (Apache-2.0)
/-- The verifier fits below the bound on the stacks on every pair with a short word. -/
private lemma verifier_lt_space (w ys : Word) (hys : ys.length ≤ g w.length) :
    (pair w ys).length + TM2Bounds.factor M.tm * M.time.eval (pair w ys).length <
      space M g t w.length := by
  have h₁ := pair_le w ys hys
  have h₂ := Nat.mul_le_mul_left (TM2Bounds.factor M.tm) (PolynomialComposition.eval_mono M.time h₁)
  unfold space
  omega

/-- From the data after the first phase, a guessed word `ys` of length at most `g(|w|)` on
the input stack of the verifier leads the last phase to the answer `f (pair w ys)`, within
`suffixCost` instructions. -/
lemma suffix_after_guess (w : Word) (ys : Word)
    (d e : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)) (r : Glue)
    (hrest : ∀ k : M.tm.K, d.store (.inr k) = [])
    (he : Good w (space M g t w.length) e) (hs : e.state = glue M L r)
    (hys : ys.length ≤ g w.length)
    (hdst : e.store (verifierInput M L) =
      ys.map (VerifierRoutine.inputSymbol M) ++ d.store (verifierInput M L))
    (hk : ∀ k, k ≠ budget M L → k ≠ verifierInput M L → e.store k = d.store k) :
    ∃ e', ExecT w (space M g t w.length) (suffixCode M L) e e' (suffixCost M g w.length) ∧
      answer M L e'.state = f (pair w ys) := by
  obtain ⟨e', he', ha⟩ := suffix_spec M L w _ ys e r he hs
    (by rw [hdst]; change _ ++ d.store (.inr M.tm.k₀) = _; rw [hrest]; simp)
    (fun k hk' => by rw [hk _ (by simp [budget]) (by simp [verifierInput, hk']), hrest])
    (by have := layout_lt_space (M := M) (g := g) (t := t) w.length
        unfold space at this ⊢
        omega)
    (verifier_lt_space w ys hys)
  refine ⟨e', he'.weaken ?_, ha⟩
  have h := Nat.mul_le_mul_right (roundCost M)
    (PolynomialComposition.eval_mono M.time (pair_le w ys hys))
  unfold suffixCost
  omega

-- adapted from lax-434930 (Apache-2.0)
/-- Every branch of the certificate program terminates within `steps` instructions, with
all stacks below `space`. -/
lemma total (w : Word) :
    TotalT w (space M g t w.length) (fullCode M L) (start M L) (steps M g t w.length) := by
  obtain ⟨d, hd, hs, hlen, hrest⟩ := prefix_spec M L w _ (layout_lt_space w.length)
  have hguess : (d.store (verifierInput M L)).length + g w.length + 1 < space M g t w.length := by
    change (d.store (.inr M.tm.k₀)).length + _ + 1 < _
    rw [hrest]
    unfold space
    simp only [List.length_nil]
    omega
  refine TotalT.det_seq hd (.seq (guess_totalT (fun _ => rfl) (budget_ne_verifierInput M L) w _
    (g w.length) d startGlue hs hd.good.2 hlen hguess) ?_)
  intro e he
  obtain ⟨ys, hys, hdst, -, ⟨b, hb⟩, hk⟩ := guess_sound (fun _ => rfl) (budget_ne_verifierInput M L)
    w _ (g w.length) d e startGlue hs hd.good.2 hlen hguess he
  obtain ⟨e', he', -⟩ := suffix_after_guess M L w ys d e _ hrest he.good.2 hb hys hdst hk
  exact .det he'

-- adapted from lax-434930 (Apache-2.0)
/-- The certificate program has an accepting branch on `w` exactly if `w` has a certificate
of length at most `g(|w|)` that the verifier accepts. -/
lemma acceptance (w : Word) :
    (∃ e, ChoiceLanguage.Exec w (space M g t w.length) (fullCode M L) (start M L) e ∧
      answer M L e.state = true) ↔
    ∃ c : Word, c.length ≤ g w.length ∧ f (pair w c) = true := by
  obtain ⟨d, hd, hs, hlen, hrest⟩ := prefix_spec M L w _ (layout_lt_space w.length)
  have hguess : (d.store (verifierInput M L)).length + g w.length + 1 < space M g t w.length := by
    change (d.store (.inr M.tm.k₀)).length + _ + 1 < _
    rw [hrest]
    unfold space
    simp only [List.length_nil]
    omega
  constructor
  · rintro ⟨e, he, ha⟩
    cases he with
    | seq hfirst hrest' =>
      obtain rfl := (ChoiceLanguage.det_exec_iff hd.exec).mp hfirst
      cases hrest' with
      | seq hg hlast =>
        obtain ⟨ys, hys, hdst, -, ⟨b, hb⟩, hk⟩ := guess_sound (fun _ => rfl)
          (budget_ne_verifierInput M L) w _ (g w.length) _ _ startGlue hs hd.good.2 hlen hguess hg
        obtain ⟨e', he', hans⟩ :=
          suffix_after_guess M L w ys _ _ _ hrest hg.good.2 hb hys hdst hk
        obtain rfl := (ChoiceLanguage.det_exec_iff he'.exec).mp hlast
        exact ⟨ys, hys, hans.symm.trans ha⟩
  · rintro ⟨c, hc, ha⟩
    obtain ⟨e, hg, hdst, -, ⟨b, hb⟩, hk⟩ := guess_complete (inj := glue M L)
      (prj := readGlue M L) (bit := VerifierRoutine.inputSymbol M) (fun _ => rfl)
      (budget_ne_verifierInput M L) w _ c.reverse d startGlue hs rfl hd.good.2
      (by simpa [hlen] using hc)
      (by rw [hlen]; exact hguess)
    rw [List.reverse_reverse] at hdst
    obtain ⟨e', he', hans⟩ :=
      suffix_after_guess M L w c d e _ hrest hg.good.2 hb hc hdst hk
    exact ⟨e', .seq (.det hd.exec) (.seq hg (.det he'.exec)), hans.trans ha⟩

include L in
/-- The machine of the certificate program decides the language of the words with an
accepted certificate of length at most `g`, and each of its computations on an input of
length `n` has at most `steps n * (2 * space n + 3) + 1` steps. -/
theorem ntime [∀ k, Fintype (M.tm.Γ k)] :
    {w : Word | ∃ c : Word, c.length ≤ g w.length ∧ f (pair w c) = true} ∈
      NTIME (fun n => steps M g t n * (2 * space M g t n + 3) + 1) :=
  ntime_of_total (fullCode M L) (layoutState M L L.start) (answer M L) (space M g t)
    (steps M g t) (fun n => Nat.zero_lt_of_lt (layout_lt_space n)) _ (total M L)
    (acceptance M L)

variable (g t) in
/-- The time of the certificate machine is polynomial in the length of the input, the bound
on the certificates and the time of the layout. -/
lemma time_le : ∃ q : Polynomial ℕ, ∀ n,
    steps M g t n * (2 * space M g t n + 3) + 1 ≤ q.eval (n + g n + t n) := by
  let T : Polynomial ℕ := M.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
  let N : Polynomial ℕ := Polynomial.C 34 * Polynomial.X + T * Polynomial.C (roundCost M) +
    Polynomial.C 34
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X +
    Polynomial.C (TM2Bounds.factor M.tm) * T + Polynomial.C 3
  refine ⟨N * (Polynomial.C 2 * B + Polynomial.C 3) + Polynomial.C 1, fun n => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n + g n + t n := ⟨_, rfl⟩
  have hT : M.time.eval (2 * n + g n + 1) ≤ M.time.eval (2 * m + 1) :=
    PolynomialComposition.eval_mono M.time (by omega)
  have h₁ := Nat.mul_le_mul_right (roundCost M) hT
  have h₂ := Nat.mul_le_mul_left (TM2Bounds.factor M.tm) hT
  have hN : steps M g t n ≤ 34 * m + M.time.eval (2 * m + 1) * roundCost M + 34 := by
    unfold steps suffixCost
    omega
  have hB : space M g t n ≤
      4 * m + TM2Bounds.factor M.tm * M.time.eval (2 * m + 1) + 3 := by
    unfold space
    omega
  rw [← hm]
  simp only [N, B, T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]
  exact Nat.add_le_add_right (Nat.mul_le_mul hN (by omega)) 1

end CertificateMachine

end

end Lax238815Proofs.TimeBridge
