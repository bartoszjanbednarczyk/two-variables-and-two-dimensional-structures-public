import Lax238815Proofs.TimeBridge.Machine
import Lax238815Proofs.PolyTimeClosure
import Lax238815.PolynomialTime
import Lax434930Proofs.FiniteAlphabet
import Lax434930Proofs.PolynomialComposition
import Lax434930Proofs.SpaceSemantics

/-!
# From polynomial-time verifiers with long certificates to nondeterministic time

A language whose members are the words `w` having a certificate `c` of length at most
`g(|w|)` that a polynomial-time verifier accepts on the pair of `w` and `c` is decided by a
nondeterministic machine with a read-only input tape and one work tape, in time polynomial
in `n + g(n) + t(n)`, where `t(n)` is the number of instructions in which a stack program
lays out `g(n)` symbols. With `g(n) = 2 ^ p(n)` for a polynomial `p`, the time is
`2 ^ q(n)` for a polynomial `q`, so the language is in `NExpTime`.

The machine is compiled from a nondeterministic stack program with the compilers of the
library lax-434930. Halting of all branches, acceptance and the space bound come from the
library; the bound on the number of steps is proved in the modules of this folder, which
thread an instruction count through the same compilers.
-/

namespace Lax238815Proofs.TimeBridge

open Turing Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open Lax434930.Certificates Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax434930Proofs

/-- Nondeterministic time is monotone in the bound. -/
theorem ntime_mono {s t : ℕ → ℕ} (h : ∀ n, s n ≤ t n) : NTIME s ⊆ NTIME t := by
  rintro A ⟨M, hdec, hs⟩
  exact ⟨M, hdec, fun w n c hr => (hs w n c hr).trans (h _)⟩

/-- Nondeterministic time `t` is contained in nondeterministic space `t + 1`: a machine all
of whose computations have at most `t n` steps visits at most `t n + 1` cells of its work
tape. -/
theorem ntime_subset_nspace (t : ℕ → ℕ) : NTIME t ⊆ NSPACE (fun n => t n + 1) := by
  rintro A ⟨M, hdec, ht⟩
  refine ⟨M, hdec, fun w n c hr => ?_⟩
  have h₁ := SpaceSemantics.workHead_le_time hr
  have h₂ := ht w n c hr
  change c.workHead < t w.length + 1
  omega

/-- A Boolean function of words is computable in polynomial time with the one-letter word of
its value as output exactly if it is computable in polynomial time with the standard
encoding of the Booleans. -/
theorem polyTime_bool_iff (V : Word → Bool) :
    PolyTime (fun z => [V z]) ↔
      Nonempty (TM2ComputableInPolyTime id Computability.encodeBool V) :=
  (PolyTimeClosure.computable_encodeBool_iff (c := V)).symm

/-- The certificate theorem for a machine: if `g` has a layout in `t` instructions and a
polynomial-time machine computes `f`, then the words with a certificate of length at most
`g` accepted by `f` form a language in nondeterministic time polynomial in
`n + g n + t n`. -/
theorem ntime_of_layout_computer {g t : ℕ → ℕ} (L : Layout g t) {f : Word → Bool}
    (M : TM2ComputableInPolyTime id Computability.encodeBool f) :
    ∃ q : Polynomial ℕ,
      {w : Word | ∃ c : Word, c.length ≤ g w.length ∧ f (pair w c) = true} ∈
        NTIME (fun n => q.eval (n + g n + t n)) := by
  obtain ⟨N, -, hN⟩ := FiniteAlphabet.computer M
  let : ∀ k, Fintype (N.tm.Γ k) := fun k => @Fintype.ofFinite _ (hN k)
  obtain ⟨q, hq⟩ := CertificateMachine.time_le N g t
  exact ⟨q, ntime_mono hq (CertificateMachine.ntime N L)⟩

/-- Certificates of length at most `g`, where `g` has a layout in `t` instructions, and a
polynomial-time verifier `V` give a language in nondeterministic time polynomial in
`n + g n + t n`. -/
theorem ntime_of_layout {g t : ℕ → ℕ} (L : Layout g t) (V : Word → Bool)
    (hV : PolyTime (fun z => [V z])) :
    ∃ q : Polynomial ℕ,
      {w : Word | ∃ c : Word, c.length ≤ g w.length ∧ V (pair w c) = true} ∈
        NTIME (fun n => q.eval (n + g n + t n)) := by
  obtain ⟨M⟩ := (polyTime_bool_iff V).mp hV
  exact ntime_of_layout_computer L M

/-- Certificates of exponential length and a polynomial-time verifier give a language in
`NExpTime`: for a polynomial `p` and a polynomial-time verifier `V`, the words `w` with a
certificate `c` of length at most `2 ^ p(|w|)` such that `V` accepts the pair of `w` and
`c` form a language in `NExpTime`. -/
theorem nexptime_of_verifier (p : Polynomial ℕ) (V : Word → Bool)
    (hV : PolyTime (fun z => [V z])) :
    {w : Word | ∃ c : Word, c.length ≤ 2 ^ p.eval w.length ∧ V (pair w c) = true} ∈
      NEXPTIME := by
  obtain ⟨q, hq⟩ := ntime_of_layout (expLayout p) V hV
  refine ⟨Polynomial.C (q.eval 1) +
    (Polynomial.X + p + ExpLayout.exponent p + Polynomial.C 2) * Polynomial.C q.natDegree,
    ntime_mono (fun n => ?_) hq⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact (PolynomialComposition.eval_mono q
    (add_two_pow_le n (p.eval n) ((ExpLayout.exponent p).eval n))).trans (eval_two_pow_le q _)

/-- A variant of `nexptime_of_verifier` for a verifier that enforces the length bound itself:
if the polynomial-time verifier `V` accepts the pair of `w` and `c` only when `c` has length
at most `2 ^ p(|w|)`, then the words `w` with a certificate `c`, of any length, such that `V`
accepts the pair of `w` and `c` form a language in `NExpTime`. -/
theorem nexptime_of_verifier' (p : Polynomial ℕ) (V : Word → Bool)
    (hV : PolyTime (fun z => [V z]))
    (hlen : ∀ w c, V (pair w c) = true → c.length ≤ 2 ^ p.eval w.length) :
    {w : Word | ∃ c : Word, V (pair w c) = true} ∈ NEXPTIME := by
  have h := nexptime_of_verifier p V hV
  convert h using 3 with w
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hlen w c hc, hc⟩, fun ⟨c, _, hc⟩ => ⟨c, hc⟩⟩

/-- Certificates of exponential length checked against a language in `P` give a language in
`NExpTime`. -/
theorem nexptime_of_mem_P (p : Polynomial ℕ) (B : Language) (hB : B ∈ P) :
    {w : Word | ∃ c : Word, c.length ≤ 2 ^ p.eval w.length ∧ pair w c ∈ B} ∈ NEXPTIME := by
  obtain ⟨f, hf, hM⟩ := hB
  have h := nexptime_of_verifier p f ((polyTime_bool_iff f).mpr hM)
  simpa only [hf] using h

/-- Universally quantified certificates of exponential length and a polynomial-time verifier
give a language in `coNExpTime`: the words `w` such that `V` rejects the pair of `w` and `c`
for every `c` of length at most `2 ^ p(|w|)`. -/
theorem conexptime_of_verifier (p : Polynomial ℕ) (V : Word → Bool)
    (hV : PolyTime (fun z => [V z])) :
    {w : Word | ∀ c : Word, c.length ≤ 2 ^ p.eval w.length → V (pair w c) = false} ∈
      coNEXPTIME := by
  have h := nexptime_of_verifier p V hV
  have he : {w : Word | ∀ c : Word, c.length ≤ 2 ^ p.eval w.length →
      V (pair w c) = false}ᶜ =
      {w : Word | ∃ c : Word, c.length ≤ 2 ^ p.eval w.length ∧ V (pair w c) = true} := by
    ext w
    simp
  change _ᶜ ∈ NEXPTIME
  rw [he]
  exact h

/-- Universally quantified certificates of exponential length checked against a language in
`P` give a language in `coNExpTime`: for a polynomial `p` and a language `B` in `P`, the words
`w` such that the pair of `w` and `c` is not in `B` for every `c` of length at most
`2 ^ p(|w|)` form a language in `coNExpTime`. -/
theorem conexptime_of_mem_P (p : Polynomial ℕ) (B : Language) (hB : B ∈ P) :
    {w : Word | ∀ c : Word, c.length ≤ 2 ^ p.eval w.length → pair w c ∉ B} ∈
      coNEXPTIME := by
  obtain ⟨f, hf, hM⟩ := hB
  have h := conexptime_of_verifier p f ((polyTime_bool_iff f).mpr hM)
  convert h using 3 with w
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [← hf]
  simp

end Lax238815Proofs.TimeBridge
