import Lax238815Proofs.Alternation.TraversalProgram
import Lax238815Proofs.Savitch.SpaceMonotone
import Lax238815.AlternatingTime

/-!
# Alternating time is contained in deterministic space

The theorem of Chandra, Kozen and Stockmeyer that alternating time is contained in
deterministic space (Alternation, J. ACM 28(1), 1981, Theorem 3.2): a language accepted by
an alternating machine that works in time `f` is decided by a deterministic machine in space
linear in `f n + n`. Here the alternating machines are those of `Lax238815.Machines` (one
two-way infinite tape, all computation paths on inputs of length `n` have at most `f n`
steps), and the deterministic machines and the classes `DSPACE` are those of lax-434930.

The setting differs from that of the cited theorem: here the time bound holds for all
computation paths on all words, so no assumption on `f` is needed (the depth-first evaluation
of the computation tree ends by itself), and the space bound is `f n + n + 3` on the work
tape of a machine with a separate read-only input tape.

* `atime_subset_dspace_add`: the language is in `DSPACE (f n + n + 3)`;
* `atime_subset_dspace`: the language is in `DSPACE (c * (f n + n + 1))` for some `c`
  (in fact `c = 3`);
* `aexptime_subset_expspace`: `AExpTime ⊆ ExpSpace`.

The three theorems are stated in `Lax238815Proofs.Alternation`; everything they are proved
from is in the namespace `Lax238815Proofs.Alternation.TimeInSpace`.
-/

namespace Lax238815Proofs.Alternation

open Lax238815.Machines Lax238815.AlternatingTime Lax238815.DecisionProblems
open Lax434930.PolynomialTime Lax434930.SpaceBounds
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax238815Proofs.Savitch.SpaceMonotone (dspace_mono)
open TimeInSpace

/-- Alternating time `f` is contained in deterministic space `f n + n + 3`: if all
computation paths of the alternating machine `M` on inputs of length `n` have at most `f n`
steps, then the set of binary words that `M` accepts, after translating the bits to letters
by `ι`, is decided by a deterministic machine whose work head stays on the first
`f n + n + 3` cells. -/
theorem atime_subset_dspace_add (M : ATM) (ι : Bool → M.Letter) (f : ℕ → ℕ)
    (hM : M.WorksInTime f) :
    {w : Word | M.Accepts (w.map ι)} ∈ DSPACE (fun n => f n + n + 3) :=
  dspace_of_execution (program M ι) (ctlStart M) (fun s => s.b) _ (fun n => by omega) _
    (fun w => program_exec ι hM w)

/-- Alternating time `f` is contained in deterministic space linear in `f n + n`:
the theorem of Chandra, Kozen and Stockmeyer that alternating time is contained in deterministic
space (Alternation, J. ACM 28(1), 1981, Theorem 3.2), for the machines of this development.
Here the time bound holds for all computation paths on all words, so no assumption on `f` is
needed, and the space is that of the work tape of a machine with a separate read-only input
tape. -/
theorem atime_subset_dspace (M : ATM) (ι : Bool → M.Letter) (f : ℕ → ℕ)
    (hM : M.WorksInTime f) :
    ∃ c : ℕ, {w : Word | M.Accepts (w.map ι)} ∈ DSPACE (fun n => c * (f n + n + 1)) :=
  ⟨3, dspace_mono (fun n => by omega) (atime_subset_dspace_add M ι f hM)⟩

/-- A space bound linear in `2 ^ (n ^ k) + n` is below `2 ^ q(n)` for the polynomial
`q = X ^ k + X + (c + 1)`. -/
lemma TimeInSpace.linear_le_two_pow (c k n : ℕ) :
    c * (2 ^ (n ^ k) + n + 1) ≤
      2 ^ (Polynomial.X ^ k + Polynomial.X + Polynomial.C (c + 1) : Polynomial ℕ).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have h₁ : n < 2 ^ n := Nat.lt_two_pow_self
  have h₂ : 1 ≤ 2 ^ (n ^ k) := Nat.one_le_two_pow
  have h₃ : c < 2 ^ c := Nat.lt_two_pow_self
  have h₄ : 2 ^ (n ^ k) + n + 1 ≤ 2 ^ (n ^ k) * 2 ^ n * 2 := by nlinarith
  calc c * (2 ^ (n ^ k) + n + 1) ≤ 2 ^ c * (2 ^ (n ^ k) * 2 ^ n * 2) :=
        Nat.mul_le_mul h₃.le h₄
    _ = 2 ^ (n ^ k + n + (c + 1)) := by ring

/-- Alternating exponential time is contained in exponential space. -/
theorem aexptime_subset_expspace : AEXPTIME ⊆ EXPSPACE := by
  rintro A ⟨M, ι, k, -, -, hM, hA⟩
  obtain ⟨c, hc⟩ := atime_subset_dspace M ι _ hM
  have hset : A = {w : Word | M.Accepts (w.map ι)} := Set.ext hA
  rw [hset]
  exact ⟨Polynomial.X ^ k + Polynomial.X + Polynomial.C (c + 1),
    dspace_mono (fun n => linear_le_two_pow c k n) hc⟩

end Lax238815Proofs.Alternation
