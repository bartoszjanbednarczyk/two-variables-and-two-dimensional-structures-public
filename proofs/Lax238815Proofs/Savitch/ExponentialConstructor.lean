import Lax434930Proofs.SavitchProofs.PolynomialConstructor

/-!
# A space-constructible exponential bound

For every polynomial `p` of positive degree, the bound `n ↦ 2 ^ (p(n) + n + 1) + 1` is
space-constructible in the sense of lax-434930. The machine is a stack program of that library.
It first lays out `p(n) + n + 1` unary symbols with the library's polynomial constructor, moves
them to a counter, and then doubles a one-symbol output once per symbol of the counter. Its
last phase scans the output and halts at position `2 ^ (p(n) + n + 1)`.
-/

namespace Lax238815Proofs.Savitch.ExponentialConstructor

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage (Exec Good popped)
open Lax434930Proofs.SavitchProofs.StackMacros (Macro)
open Lax434930Proofs.SavitchProofs.UnaryPolynomial
open Lax434930Proofs.SavitchDefinitions.SpaceConstructibility

noncomputable section

variable {m : ℕ}

/-- The doubling step: copy the output stack to the input stack, then put the copy on top of
the output stack. -/
def doubling (m : ℕ) : Macro (Register m) Unit Unit :=
  Macro.seq (Macro.copy .output .input .aux) (Macro.copyAppend .input .output .aux)

/-- On a unary output of length `len` and an empty auxiliary stack, the doubling step can run
as soon as `2 * len` is below the bound. It doubles the output, and it changes neither the
auxiliary stack nor the counters. -/
lemma doubling_spec (w : Word) (bound len : ℕ) (d : Data m) (ha : d.store .aux = [])
    (ho : d.store .output = List.replicate len ()) (hb : 2 * len < bound) :
    (doubling m).guard w bound d ∧
      ((doubling m).result w d).store .output = List.replicate (2 * len) () ∧
      ((doubling m).result w d).store .aux = [] ∧
      ∀ k : Fin m, ((doubling m).result w d).store (.counter k) = d.store (.counter k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [doubling, Macro.seq, Macro.copy, Macro.copyAppend, ha, ho]
    omega
  · simp [doubling, Macro.seq, Macro.copy, Macro.copyAppend, StackRoutines.copiedAppend, ho,
      two_mul]
  · simp [doubling, Macro.seq, Macro.copy, Macro.copyAppend, StackRoutines.copiedAppend, ha]
  · intro k
    simp [doubling, Macro.seq, Macro.copy, Macro.copyAppend, StackRoutines.copiedAppend]

-- adapted from lax-434930 (Apache-2.0)
/-- The doubling loop: if the data respect the bound, the auxiliary stack is empty, the
counter `k` holds `count` symbols and the output is unary of length `len`, then repeating the
doubling step until the counter is empty yields a unary output of length `2 ^ count * len`,
provided that this number is below the bound. -/
lemma doubling_loop (k : Fin m) (w : Word) (bound count len : ℕ) (d : Data m)
    (hd : Good w bound d) (ha : d.store .aux = [])
    (hk : d.store (.counter k) = List.replicate count ())
    (ho : d.store .output = List.replicate len ()) (hb : 2 ^ count * len < bound) :
    ∃ e : Data m, Exec w bound (repeatCode k (doubling m).code) d e ∧
      e.store .output = List.replicate (2 ^ count * len) () := by
  induction count generalizing d len with
  | zero =>
    let dr := popped d (.counter k) (fun s v => {s with value := v})
    have hr : Exec w bound (StackRoutines.read (.counter k)) d dr := .pop d _ _ hd
    have hv : dr.state.value.isSome = false := by simp [dr, popped, hk]
    have hl := Exec.loop_false (fun s => s.value.isSome)
      (.seq (doubling m).code (StackRoutines.read (.counter k))) dr hr.good.2 hv
    exact ⟨dr, .seq hr hl, by simp [dr, popped, ho]⟩
  | succ count ih =>
    let dr := popped d (.counter k) (fun s v => {s with value := v})
    have hr : Exec w bound (StackRoutines.read (.counter k)) d dr := .pop d _ _ hd
    have hra : dr.store .aux = [] := by simpa [dr, popped] using ha
    have hro : dr.store .output = List.replicate len () := by simpa [dr, popped] using ho
    have hrk : dr.store (.counter k) = List.replicate count () := by simp [dr, popped, hk]
    have hpow : 2 ^ (count + 1) * len = 2 ^ count * (2 * len) := by ring
    have hle : 2 * len ≤ 2 ^ count * (2 * len) := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨hg, heo, hea, hec⟩ := doubling_spec w bound len dr hra hro (by omega)
    have hbody := (doubling m).correct w bound dr hr.good.2 hg
    obtain ⟨e, he, hout⟩ := ih (2 * len) ((doubling m).result w dr) hbody.good.2 hea
      (by rw [hec k, hrk]) heo (by omega)
    cases he with
    | @seq _ _ _ _ _ hread hloop =>
      exact ⟨e, .seq hr (.loop_true (by simp [dr, popped, hk]) (.seq hbody hread) hloop),
        by rw [hout, hpow]⟩

/-- The preparation of the doubling loop: move the unary output to the counter `k` and leave
one symbol on the output stack. -/
def prepare (k : Fin m) : Macro (Register m) Unit Unit :=
  Macro.seq (Macro.transfer .output (.counter k)) (Macro.push .output (fun _ => ()))

/-- If the output is unary of length `len` and the counter `k` and the auxiliary stack are
empty, then the preparation can run under every bound above `len + 1`. Afterwards the
counter `k` holds `len` symbols, the output holds one symbol, and the auxiliary stack is
empty. -/
lemma prepare_spec (k : Fin m) (w : Word) (bound len : ℕ) (d : Data m)
    (ha : d.store .aux = []) (hk : d.store (.counter k) = [])
    (ho : d.store .output = List.replicate len ()) (hb : len + 1 < bound) :
    (prepare k).guard w bound d ∧
      ((prepare k).result w d).store .output = List.replicate 1 () ∧
      ((prepare k).result w d).store .aux = [] ∧
      ((prepare k).result w d).store (.counter k) = List.replicate len () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [prepare, Macro.seq, Macro.transfer, Macro.push, StackRoutines.transferred, hk, ho]
    omega
  · simp [prepare, Macro.seq, Macro.transfer, Macro.push, StackRoutines.transferred,
      StackLanguage.pushed]
  · simp [prepare, Macro.seq, Macro.transfer, Macro.push, StackRoutines.transferred,
      StackLanguage.pushed, ha]
  · simp [prepare, Macro.seq, Macro.transfer, Macro.push, StackRoutines.transferred,
      StackLanguage.pushed, hk, ho]

/-- The stack program of the exponential bound: lay out `p(n) + n + 1` unary symbols, move
them to the counter `k`, and double a one-symbol output once per symbol of the counter. -/
def exponentialCode (p : Polynomial ℕ) (k : Fin p.natDegree) : Code p.natDegree :=
  .seq (constructorCode p) (.seq (prepare k).code (repeatCode k (doubling p.natDegree).code))

-- adapted from lax-434930 (Apache-2.0)
/-- Under every bound above `p(n) + n + 1`, the polynomial constructor of lax-434930 runs
from the initial data to data whose output stack is unary of length `p(n) + n + 1`, and whose
auxiliary stack and counters are empty. -/
lemma layout_exec (p : Polynomial ℕ) (w : Word) (bound : ℕ)
    (hb : p.eval w.length + w.length + 1 < bound) :
    ∃ d : Data p.natDegree,
      Exec w bound (constructorCode p) ⟨initial p.natDegree, 0, fun _ => []⟩ d ∧
      d.store .output = List.replicate (p.eval w.length + w.length + 1) () ∧
      d.store .aux = [] ∧ ∀ k : Fin p.natDegree, d.store (.counter k) = [] := by
  have hcount := count_exec p.natDegree w bound (by omega)
  have hpad := padding_spec p.natDegree w bound (by omega)
  have hp : Exec w bound (padding p.natDegree).code (countResult p.natDegree w)
      (padded p.natDegree w) := by
    rw [← hpad.2]
    exact (padding p.natDegree).correct w bound _ hcount.good.2 hpad.1
  have hpoly := polynomial_exec p w.length w bound (padded p.natDegree w) hp.good.2
    (by simp [padded, countResult]) (by simp [padded, countResult])
    (by intro j; simp [padded, countResult])
    (by simp [padded]; omega)
  refine ⟨_, .seq hcount (.seq hp hpoly), ?_, ?_, ?_⟩
  · simp [grown, padded, Nat.add_assoc]
  · simp [grown, padded, countResult]
  · intro j
    simp [grown, padded, countResult]

/-- Under the bound `2 ^ (p(n) + n + 1) + 1`, the program runs from the initial data to data
whose output stack has exactly `2 ^ (p(n) + n + 1)` symbols. -/
lemma exponential_exec (p : Polynomial ℕ) (k : Fin p.natDegree) (w : Word) :
    ∃ e : Data p.natDegree,
      Exec w (2 ^ (p.eval w.length + w.length + 1) + 1) (exponentialCode p k)
        ⟨initial p.natDegree, 0, fun _ => []⟩ e ∧
      (e.store .output).length = 2 ^ (p.eval w.length + w.length + 1) := by
  have hlen := Nat.lt_two_pow_self (n := p.eval w.length + w.length + 1)
  generalize hl : p.eval w.length + w.length + 1 = len at hlen ⊢
  obtain ⟨d, hd, hdo, hda, hdk⟩ := layout_exec p w (2 ^ len + 1) (by omega)
  rw [hl] at hdo
  obtain ⟨hg, heo, hea, hek⟩ := prepare_spec k w (2 ^ len + 1) len d hda (hdk k) hdo (by omega)
  have hprep := (prepare k).correct w (2 ^ len + 1) d hd.good.2 hg
  obtain ⟨e, he, hout⟩ := doubling_loop k w (2 ^ len + 1) len 1 ((prepare k).result w d)
    hprep.good.2 hea hek heo (by omega)
  exact ⟨e, .seq hd (.seq hprep he), by simp [hout]⟩

/-- The machine of the exponential bound: it runs the stack program and then scans its
output stack from the left end to the first cell beyond it. -/
def exponentialConstructor (p : Polynomial ℕ) (k : Fin p.natDegree) : Machine :=
  ParkMachine.stackMachine (exponentialCode p k) (initial p.natDegree) .output

/-- For every polynomial `p` of positive degree, the bound `2 ^ (p(n) + n + 1) + 1` is
space-constructible: a deterministic machine halts on every input of length `n` at work
position `2 ^ (p(n) + n + 1)`, and its work head never goes beyond this position. -/
theorem exponential_constructible (p : Polynomial ℕ) (hp : 0 < p.natDegree) :
    Constructible (fun n => 2 ^ (p.eval n + n + 1) + 1) := by
  let k : Fin p.natDegree := ⟨0, hp⟩
  refine ⟨exponentialConstructor p k,
    ParkMachine.deterministic _ _ (StackMachine.deterministic _), ?_⟩
  intro w
  obtain ⟨e, he, hout⟩ := exponential_exec p k w
  obtain ⟨hh, hs, t, c, hr, ht, hc⟩ := ParkMachine.stack_execution (exponentialCode p k)
    (initial p.natDegree) .output w _ (Nat.succ_pos _) e he
  exact ⟨hh, hs, t, c, hr, ht, by rw [hc, hout]⟩

end

end Lax238815Proofs.Savitch.ExponentialConstructor
