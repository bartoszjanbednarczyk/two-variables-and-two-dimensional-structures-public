import Lax238815Proofs.TimeBridge.Guess
import Lax434930Proofs.InclusionAux.InputPairBuilder

/-!
# Pairing the input with a word on a stack

A deterministic stack program that turns a stack holding a word `c` into a stack holding the
pair of the input `w` and `c`, in the encoding of lax-434930: it pushes the separator, moves
the input head to the right end, and then walks to the left, pushing the two letters that
encode each input letter. It executes at most `14 * |w| + 14` instructions. The walk to the
left, the program and their proofs are adapted from `InclusionAux/InputPairBuilder.lean` of
lax-434930 (Apache-2.0), to carry the instruction count.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux
open scoped Classical

noncomputable section

/-- The input symbol at the position after the input is the right end marker. -/
private lemma readInput_right (w : Word) : readInput w (w.length + 1) = .rightEnd := by
  simp [readInput]

/-- The input symbol at a position `i + 1` inside the input is the letter `w[i]`. -/
private lemma readInput_bit (w : Word) (i : ℕ) (hi : i < w.length) :
    readInput w (i + 1) = .bit w[i] := by
  simp [readInput, List.getElem?_eq_getElem hi]

/-- No position up to the last letter of the input carries the right end marker. -/
private lemma readInput_ne_right (w : Word) (i : ℕ) (hi : i ≤ w.length) :
    readInput w i ≠ .rightEnd := by
  cases i with
  | zero => simp [readInput]
  | succ i => rw [readInput_bit w i (by omega)]; simp

/-- The input symbol is a letter. -/
def isBit : InputSymbol → Bool
  | .bit _ => true
  | _ => false

/-- The letter of an input symbol, and `false` for the end markers. -/
def bitOf : InputSymbol → Bool
  | .bit b => b
  | _ => false

variable {K Γ τ : Type} (inj : Glue → τ) (prj : τ → Glue) (dst : K) (bit : Bool → Γ)

/-- Read the input symbol under the head into the register. -/
def readSym : Command K Γ τ := .input (fun s i => inj {prj s with sym := i})

/-- Move the input head to the right end marker. -/
def toRight : Command K Γ τ :=
  .seq (readSym inj prj) (.loop (fun s => decide ((prj s).sym ≠ .rightEnd))
    (.seq (.move (fun _ => .right)) (readSym inj prj)))

/-- Move the input head one position to the left and read. -/
def stepLeft : Command K Γ τ := .seq (.move (fun _ => .left)) (readSym inj prj)

-- adapted from lax-434930 (Apache-2.0)
/-- Walk to the left over the input, pushing the two letters that encode each input
letter. -/
def encodeInput : Command K Γ τ :=
  .seq (stepLeft inj prj) (.loop (fun s => isBit (prj s).sym)
    (.seq (.push (fun _ => dst) (fun s => bit (bitOf (prj s).sym)))
      (.seq (.push (fun _ => dst) (fun _ => bit false)) (stepLeft inj prj))))

-- adapted from lax-434930 (Apache-2.0)
/-- Put the pair of the input and the word on the stack `dst` in place of the word. -/
def pairCode : Command K Γ τ :=
  .seq (.push (fun _ => dst) (fun _ => bit true))
    (.seq (toRight inj prj) (encodeInput inj prj dst bit))

variable {inj prj dst bit}

/-- The loop of `toRight`, entered `m` positions before the right end marker, executes
`5 * m` instructions and changes only the input head and the registers. -/
lemma toRight_loop (hprj : ∀ g, prj (inj g) = g) (w : Word) (bound : ℕ) (m : ℕ)
    (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d)
    (hsym : g.sym = readInput w d.inputHead) (hm : d.inputHead + m = w.length + 1) :
    ∃ e, ExecT w bound (.loop (fun s => decide ((prj s).sym ≠ .rightEnd))
        (.seq (.move (fun _ => .right)) (readSym inj prj))) d e (m * 5) ∧
      e.inputHead = w.length + 1 ∧ (∃ g', e.state = inj g') ∧ e.store = d.store := by
  induction m generalizing d g with
  | zero =>
    have hh : d.inputHead = w.length + 1 := by omega
    refine ⟨d, (ExecT.loop_false _ _ d hd ?_).weaken (Nat.zero_le _), hh, ⟨g, hs⟩, rfl⟩
    simp [hs, hprj, hsym, hh, readInput_right]
  | succ m ih =>
    have hne := readInput_ne_right w d.inputHead (by omega)
    have h₁ : ExecT w bound (.move (fun _ => .right)) d (moved w d .right) 1 := .move d _ hd
    have hmin : min (Move.right.apply d.inputHead) (w.length + 1) = d.inputHead + 1 := by
      simp only [Move.apply]
      omega
    have hhead : (moved w d .right).inputHead = d.inputHead + 1 := hmin
    have h₂ : ExecT w bound (readSym inj prj) (moved w d .right)
        (assigned (moved w d .right)
          (inj {prj (moved w d .right).state with
            sym := readInput w (moved w d .right).inputHead})) 1 := .input _ _ h₁.good.2
    obtain ⟨e, he, hie, hse, hstore⟩ := ih _ ⟨g.flag, g.bit, readInput w (d.inputHead + 1)⟩
      (by simp [assigned, moved, hs, hprj, hmin]) h₂.good.2
      (by simp [assigned, hhead]) (by simp only [assigned, hhead]; omega)
    refine ⟨e, (ExecT.loop_true (by simp [hs, hprj, hsym, hne]) (ExecT.seq h₁ h₂) he).weaken
      (by omega), hie, hse, ?_⟩
    rw [hstore]
    rfl

/-- The command `toRight` executes at most `5 * |w| + 7` instructions and moves the input
head to the right end marker; it changes nothing else but the registers. -/
lemma toRight_spec (hprj : ∀ g, prj (inj g) = g) (w : Word) (bound : ℕ)
    (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d) :
    ∃ e, ExecT w bound (toRight inj prj) d e (5 * w.length + 7) ∧
      e.inputHead = w.length + 1 ∧ (∃ g', e.state = inj g') ∧ e.store = d.store := by
  have h₁ : ExecT w bound (readSym inj prj) d
      (assigned d (inj {prj d.state with sym := readInput w d.inputHead})) 1 :=
    .input d _ hd
  have hle : d.inputHead ≤ w.length + 1 := hd.1
  obtain ⟨e, he, hie, hse, hstore⟩ := toRight_loop hprj w bound (w.length + 1 - d.inputHead)
    _ ⟨g.flag, g.bit, readInput w d.inputHead⟩ (by simp [assigned, hs, hprj]) h₁.good.2
    (by simp [assigned]) (by simp only [assigned]; omega)
  refine ⟨e, (ExecT.seq h₁ he).weaken ?_, hie, hse, by rw [hstore]; rfl⟩
  have : (w.length + 1 - d.inputHead) * 5 ≤ (w.length + 1) * 5 :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- The command `stepLeft` executes three instructions, moves the head one position to the
left and reads the symbol there. -/
lemma stepLeft_spec (hprj : ∀ g, prj (inj g) = g) (w : Word) (bound : ℕ)
    (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d) :
    ∃ e, ExecT w bound (stepLeft inj prj) d e 3 ∧ e.inputHead = d.inputHead - 1 ∧
      e.state = inj ⟨g.flag, g.bit, readInput w (d.inputHead - 1)⟩ ∧ e.store = d.store := by
  have h₁ : ExecT w bound (.move (fun _ => .left)) d (moved w d .left) 1 := .move d _ hd
  have hle : d.inputHead ≤ w.length + 1 := hd.1
  have hmin : min (Move.left.apply d.inputHead) (w.length + 1) = d.inputHead - 1 := by
    simp only [Move.apply]
    omega
  have hhead : (moved w d .left).inputHead = d.inputHead - 1 := hmin
  have h₂ : ExecT w bound (readSym inj prj) (moved w d .left)
      (assigned (moved w d .left)
        (inj {prj (moved w d .left).state with
          sym := readInput w (moved w d .left).inputHead})) 1 := .input _ _ h₁.good.2
  exact ⟨_, ExecT.seq h₁ h₂, by simp [assigned, hhead],
    by simp [assigned, moved, hs, hprj, hmin], rfl⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The loop of `encodeInput`, entered with the head on position `i`, executes `9 * i`
instructions and pushes the code of the first `i` input letters. -/
lemma encode_loop (hprj : ∀ g, prj (inj g) = g) (w : Word) (bound : ℕ) (i : ℕ)
    (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d)
    (hi : d.inputHead = i) (hn : i ≤ w.length) (hsym : g.sym = readInput w i)
    (hb : (d.store dst).length + 2 * i < bound) :
    ∃ e, ExecT w bound (.loop (fun s => isBit (prj s).sym)
        (.seq (.push (fun _ => dst) (fun s => bit (bitOf (prj s).sym)))
          (.seq (.push (fun _ => dst) (fun _ => bit false)) (stepLeft inj prj)))) d e
        (i * 9) ∧
      e.inputHead = 0 ∧ (∃ g', e.state = inj g') ∧
      e.store dst = InputPairBuilder.encodedInput bit (w.take i) ++ d.store dst ∧
      ∀ k, k ≠ dst → e.store k = d.store k := by
  induction i generalizing d g with
  | zero =>
    refine ⟨d, (ExecT.loop_false _ _ d hd ?_).weaken (Nat.zero_le _), hi, ⟨g, hs⟩,
      by simp [InputPairBuilder.encodedInput], fun _ _ => rfl⟩
    simp [hs, hprj, hsym, readInput, isBit]
  | succ i ih =>
    have hil : i < w.length := by omega
    have hsym' : g.sym = .bit w[i] := by rw [hsym, readInput_bit w i hil]
    have hg₁ : Good w bound (pushed d dst (bit (bitOf (prj d.state).sym))) :=
      good_pushed hd _ _ (by omega)
    have h₁ : ExecT w bound (.push (fun _ => dst) (fun s => bit (bitOf (prj s).sym))) d
        (pushed d dst (bit (bitOf (prj d.state).sym))) 1 := .push d _ _ hd hg₁
    have hg₂ : Good w bound (pushed (pushed d dst (bit (bitOf (prj d.state).sym))) dst
        (bit false)) :=
      good_pushed hg₁ _ _ (by simp only [pushed, Function.update_self, List.length_cons]; omega)
    have h₂ : ExecT w bound (.push (fun _ => dst) (fun _ => bit false))
        (pushed d dst (bit (bitOf (prj d.state).sym)))
        (pushed (pushed d dst (bit (bitOf (prj d.state).sym))) dst (bit false)) 1 :=
      .push _ _ _ hg₁ hg₂
    obtain ⟨e₃, h₃, hi₃, hs₃, hstore₃⟩ := stepLeft_spec hprj w bound
      (pushed (pushed d dst (bit (bitOf (prj d.state).sym))) dst (bit false)) g
      (by simp [pushed, hs]) hg₂
    have hdst₃ : e₃.store dst = bit false :: bit w[i] :: d.store dst := by
      rw [hstore₃]
      simp [pushed, hs, hprj, hsym', bitOf]
    obtain ⟨e, he, hie, hse, hdste, hke⟩ := ih e₃ _ hs₃ h₃.good.2
      (by rw [hi₃]; simp [pushed, hi]) (by omega)
      (by simp [pushed, hi])
      (by rw [hdst₃]; simp only [List.length_cons]; omega)
    refine ⟨e, (ExecT.loop_true (by simp [hs, hprj, hsym', isBit])
      (ExecT.seq h₁ (ExecT.seq h₂ h₃)) he).weaken (by omega), hie, hse, ?_, ?_⟩
    · rw [hdste, hdst₃, List.take_succ_eq_append_getElem hil, InputPairBuilder.encodedInput,
        InputPairBuilder.encodedInput, List.flatMap_append]
      simp
    · intro k hk
      rw [hke k hk, hstore₃]
      simp [pushed, Function.update_of_ne hk]

-- adapted from lax-434930 (Apache-2.0)
/-- The command `pairCode` executes at most `14 * |w| + 14` instructions. It replaces the
word on the stack `dst` by the pair of the input and that word, moves the input head to the
left end, and changes nothing else but the registers. -/
lemma pair_spec (hprj : ∀ g, prj (inj g) = g) (w : Word) (bound : ℕ)
    (d : Data K Γ τ) (g : Glue) (hs : d.state = inj g) (hd : Good w bound d)
    (hb : (d.store dst).length + 2 * w.length + 2 < bound) :
    ∃ e, ExecT w bound (pairCode inj prj dst bit) d e (14 * w.length + 14) ∧
      e.inputHead = 0 ∧ (∃ g', e.state = inj g') ∧
      e.store dst = InputPairBuilder.encodedInput bit w ++ bit true :: d.store dst ∧
      ∀ k, k ≠ dst → e.store k = d.store k := by
  have hg₁ : Good w bound (pushed d dst (bit true)) := good_pushed hd _ _ (by omega)
  have h₁ : ExecT w bound (.push (fun _ => dst) (fun _ => bit true)) d
      (pushed d dst (bit true)) 1 := .push d _ _ hd hg₁
  obtain ⟨e₂, h₂, hi₂, ⟨g₂, hs₂⟩, hstore₂⟩ := toRight_spec hprj w bound
    (pushed d dst (bit true)) g (by simp [pushed, hs]) hg₁
  obtain ⟨e₃, h₃, hi₃, hs₃, hstore₃⟩ := stepLeft_spec hprj w bound e₂ g₂ hs₂ h₂.good.2
  have hdst₃ : e₃.store dst = bit true :: d.store dst := by
    rw [hstore₃, hstore₂]
    simp [pushed]
  obtain ⟨e, he, hie, hse, hdste, hke⟩ := encode_loop (dst := dst) (bit := bit) hprj w bound
    w.length e₃ _ hs₃ h₃.good.2 (by rw [hi₃, hi₂]; rfl) le_rfl (by rw [hi₂]; rfl)
    (by rw [hdst₃]; simp only [List.length_cons]; omega)
  refine ⟨e, (ExecT.seq h₁ (ExecT.seq h₂ (ExecT.seq h₃ he))).weaken (by omega), hie, hse,
    ?_, ?_⟩
  · rw [hdste, hdst₃, List.take_length]
  · intro k hk
    rw [hke k hk, hstore₃, hstore₂]
    simp [pushed, Function.update_of_ne hk]

end

end Lax238815Proofs.TimeBridge
