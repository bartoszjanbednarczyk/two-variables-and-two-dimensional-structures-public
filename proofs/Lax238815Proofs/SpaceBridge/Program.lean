import Lax238815Proofs.TimeBridge.Machine
import Lax238815Proofs.SpaceBridge.Routines

/-!
# The walk machine: its stacks, states and program

Given a layout of a bound `g` and a polynomial-time machine with stacks that computes a
Boolean function `f` of words, the *walk machine* is a nondeterministic stack program that
keeps a current word `c`, initially empty, and repeats the following round. It increments a
binary counter of `g(|w|) + 1` bits and rejects if the counter overflows. It guesses a word
`y` of length at most `g(|w|)`, writes the word `c ++ true :: y` after the encoded input, and
runs the machine on this pair. If the machine rejects, the program rejects. If the machine
accepts and `y` is empty, the program accepts. Otherwise `y` becomes the current word.

The counter makes every branch halt, and it allows `2 ^ (g(|w|) + 1) - 1` rounds, which is
enough to reach the empty word whenever it can be reached at all. This file defines the
program and the invariant of its loop. The maps of stacks and states follow
`InclusionAux/CertificateMachine.lean` of lax-434930 (Apache-2.0).
-/

namespace Lax238815Proofs.SpaceBridge

/-- The stacks of the glue code: the budget of the guessing loop, the guessed word, the
current word, the counter, and a temporary stack. -/
inductive WalkMachine.Slot
  /-- The budget of the guessing loop. -/
  | budget
  /-- The guessed word. -/
  | next
  /-- The current word. -/
  | current
  /-- The counter of the rounds. -/
  | counter
  /-- The temporary stack. -/
  | aux
  deriving DecidableEq

/-- There are finitely many stacks of the glue code. -/
instance WalkMachine.Slot.instFintype : Fintype WalkMachine.Slot :=
  ⟨{.budget, .next, .current, .counter, .aux}, fun x => by cases x <;> simp⟩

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

/-- The stacks: those of the layout, those of the verifier, and those of the glue code. -/
abbrev Key := L.K ⊕ (M.tm.K ⊕ Slot)

/-- The part of a state that belongs to one of the three components: a state of the layout,
a state of the verifier, or the bit of the glue code. -/
abbrev User := L.σ ⊕ (VerifierRoutine.Control M ⊕ Bool)

/-- The states: the registers of the stack routines of lax-434930 around a state of one of
the components. -/
abbrev State := StackRoutines.Control (VerifierRoutine.Alphabet M) (User M L)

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
  key k := .inr (.inl k)
  read := fun j => match j with | .inr (.inl k) => some k | _ => none
  read_key _ := rfl
  key_read j k h := by
    rcases j with j | j | j <;> simp_all

-- adapted from lax-434930 (Apache-2.0)
/-- A state of the layout as a state of the program. -/
def layoutState (s : L.σ) : State M L := ⟨.inl s, none, false, .leftEnd, none⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The state of the layout inside a state of the program. -/
def readLayout (s : State M L) : L.σ :=
  match s.user with
  | .inl s => s
  | .inr _ => L.start

-- adapted from lax-434930 (Apache-2.0)
/-- A state of the verifier as a state of the program. -/
def verifierState (s : VerifierRoutine.Control M) : State M L :=
  ⟨.inr (.inl s), none, false, .leftEnd, none⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The state of the verifier inside a state of the program. -/
def readVerifier (s : State M L) : VerifierRoutine.Control M :=
  match s.user with
  | .inr (.inl s) => s
  | _ => VerifierRoutine.initialControl M

/-- The registers of the glue code as a state of the program. -/
def glue (r : Glue) : State M L := ⟨.inr (.inr r.bit), none, r.flag, r.sym, none⟩

/-- The registers of the glue code inside a state of the program. -/
def readGlue (s : State M L) : Glue :=
  ⟨s.flag, match s.user with | .inr (.inr b) => b | _ => false, s.input⟩

/-- Reading the registers of the glue code from the state that holds them gives them back. -/
lemma readGlue_glue (r : Glue) : readGlue M L (glue M L r) = r := rfl

/-- The symbol that stands for a bit on the stacks of the glue code. -/
def bit (b : Bool) : VerifierRoutine.Alphabet M := VerifierRoutine.inputSymbol M b

/-- The bit for which a symbol stands. -/
def readBit (a : VerifierRoutine.Alphabet M) : Bool := VerifierRoutine.inputRead M a

/-- Reading the symbol of a bit gives the bit. -/
lemma readBit_bit (b : Bool) : readBit M (bit M b) = b := VerifierRoutine.input_read M b

/-- The stack on which the layout puts its symbols; it is never changed afterwards. -/
def master : Key M L := .inl L.out

/-- The input stack of the verifier. -/
def verifierInput : Key M L := .inr (.inl M.tm.k₀)

/-- The output stack of the verifier. -/
def output : Key M L := .inr (.inl M.tm.k₁)

/-- The stack that holds the budget of the guessing loop. -/
def budget : Key M L := .inr (.inr .budget)

/-- The stack that holds the guessed word. -/
def next : Key M L := .inr (.inr .next)

/-- The stack that holds the current word. -/
def current : Key M L := .inr (.inr .current)

/-- The stack that holds the counter, least significant bit on top. -/
def counter : Key M L := .inr (.inr .counter)

/-- The temporary stack. -/
def aux : Key M L := .inr (.inr .aux)

/-- The registers at the start of a round and of the guessing loop: the flag is set. -/
def goGlue : Glue := ⟨true, false, .leftEnd⟩

/-- The registers of a rejecting end: neither the flag nor the bit is set. -/
def stopGlue : Glue := ⟨false, false, .leftEnd⟩

/-- The first phase: lay out the bound, make a counter of one more bit than the bound, all
zero, and set the flag of the loop. -/
def initCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (CommandEmbedding.command (layoutKeys M L) (fun _ : Unit => bit M false) (fun _ => ())
      (layoutState M L) (readLayout M L) L.code)
    (.seq (StackRoutines.copy (master M L) (counter M L) (aux M L))
      (.seq (.push (fun _ => counter M L) (fun _ => bit M false))
        (.assign (fun _ => glue M L goGlue))))

/-- The start of a round: increment the counter; the flag tells whether it overflowed. -/
def tickCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  BinaryCounter.counter (counter M L) (aux M L) (bit M) (readBit M)

/-- The rejecting end of a round. -/
def stopCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .assign (fun _ => glue M L stopGlue)

/-- Before the guess: refill the budget, clear the stack of the guessed word, and set the
flag of the guessing loop. -/
def prepareCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (StackRoutines.copy (master M L) (budget M L) (aux M L))
    (.seq (StackRoutines.clear (next M L)) (.assign (fun _ => glue M L goGlue)))

-- adapted from lax-434930 (Apache-2.0)
/-- Run the verifier on its input stack and store its output bit in the flag. -/
def verifyCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (.assign (fun _ => verifierState M L (VerifierRoutine.initialControl M)))
    (.seq (VerifierRoutine.code M (verifierKeys M L) (verifierState M L) (readVerifier M L))
      (.pop (fun _ => output M L) (fun _ v => glue M L
        ⟨(v.map (VerifierRoutine.outputRead M)).getD false, false, .leftEnd⟩)))

/-- After an accepted guess: the guessed word becomes the current word; the flag is set if
it is not empty, and the bit is set if it is empty. -/
def adoptCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (StackRoutines.copy (next M L) (current M L) (aux M L))
    (.pop (fun _ => next M L) (fun _ v => glue M L ⟨v.isSome, !v.isSome, .leftEnd⟩))

/-- After the guess: write the current word, the separator and the guessed word on the input
stack of the verifier, pair the input with them, run the verifier, and adopt the guessed word
if the verifier accepts. -/
def checkCode : Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (StackRoutines.copy (next M L) (verifierInput M L) (aux M L))
    (.seq (.push (fun _ => verifierInput M L) (fun _ => bit M true))
      (.seq (StackRoutines.copyAppend (current M L) (verifierInput M L) (aux M L))
        (.seq (pairCode (glue M L) (readGlue M L) (verifierInput M L) (bit M))
          (.seq (verifyCode M L)
            (.branch (fun s => s.flag) (adoptCode M L) .skip)))))

/-- One round of the walk machine. -/
def bodyCode : ChoiceLanguage.Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (.det (tickCode M L))
    (.branch (fun s => s.flag) (.det (stopCode M L))
      (.seq (.det (prepareCode M L))
        (.seq (guessCode (glue M L) (readGlue M L) (budget M L) (next M L) (bit M))
          (.det (checkCode M L)))))

/-- The loop of the walk machine: repeat the round while the flag is set. -/
def loopCode : ChoiceLanguage.Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .loop (fun s => s.flag) (bodyCode M L)

/-- The walk machine as a program. -/
def fullCode : ChoiceLanguage.Command (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  .seq (.det (initCode M L)) (loopCode M L)

/-- The data at the start of the walk machine. -/
def start : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L) :=
  ⟨layoutState M L L.start, 0, fun _ => []⟩

/-- The answer of the walk machine: the bit of the glue code. -/
def answer (s : State M L) : Bool := (readGlue M L s).bit

/-- The bound on the stacks on inputs of length `n`: the time of the layout, the length of
the longest pair, and the space of the verifier on it. -/
def space (g t : ℕ → ℕ) (n : ℕ) : ℕ :=
  t n + (2 * n + 2 * g n + 4) + TM2Bounds.factor M.tm * M.time.eval (2 * n + 2 * g n + 2) + 1

/-- The step relation of the walk machine on the input `w`: the guessed word `y` has length
at most `G`, and the verifier accepts the pair of `w` and `c ++ true :: y`. -/
def Step (f : Word → Bool) (G : ℕ) (w c y : Word) : Prop :=
  y.length ≤ G ∧ f (pair w (c ++ true :: y)) = true

/-- The invariant of the loop on the input `w`, for the current word `c` and the counter
`v`: all stacks are below the bound, the layout stack holds `g(|w|)` symbols, the current
word and the counter are on their stacks, the temporary stack and the stacks of the verifier
are empty, the current word has length at most `g(|w|)`, and the counter has `g(|w|) + 1`
bits. -/
structure Inv (w : Word) (d : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L))
    (c v : Word) : Prop where
  /-- All stacks are below the bound. -/
  good : Good w (space M g t w.length) d
  /-- The layout stack holds `g(|w|)` symbols. -/
  master_eq : d.store (master M L) = List.replicate (g w.length) (bit M false)
  /-- The current word is on its stack. -/
  current_eq : d.store (current M L) = c.map (bit M)
  /-- The counter is on its stack. -/
  counter_eq : d.store (counter M L) = v.map (bit M)
  /-- The temporary stack is empty. -/
  aux_eq : d.store (aux M L) = []
  /-- The stacks of the verifier are empty. -/
  verifier_eq : ∀ k : M.tm.K, d.store (.inr (.inl k)) = []
  /-- The current word has length at most `g(|w|)`. -/
  current_le : c.length ≤ g w.length
  /-- The counter has `g(|w|) + 1` bits. -/
  counter_length : v.length = g w.length + 1

variable {M L}

/-- The invariant passes to data with the same content on the stacks that it mentions. -/
lemma Inv.of_eq {w : Word} {d e : Data (Key M L) (VerifierRoutine.Alphabet M) (State M L)}
    {c v : Word} (h : Inv M L w d c v) (hg : Good w (space M g t w.length) e)
    (hm : e.store (master M L) = d.store (master M L))
    (hc : e.store (current M L) = d.store (current M L))
    (hv : e.store (counter M L) = d.store (counter M L))
    (ha : e.store (aux M L) = d.store (aux M L))
    (hk : ∀ k : M.tm.K, e.store (.inr (.inl k)) = d.store (.inr (.inl k))) :
    Inv M L w e c v :=
  ⟨hg, hm.trans h.master_eq, hc.trans h.current_eq, hv.trans h.counter_eq, ha.trans h.aux_eq,
    fun k => (hk k).trans (h.verifier_eq k), h.current_le, h.counter_length⟩

end WalkMachine

end

end Lax238815Proofs.SpaceBridge
