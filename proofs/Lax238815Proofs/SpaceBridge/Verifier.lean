import Lax238815Proofs.SpaceBridge.Program
import Lax238815Proofs.SpaceBridge.Paths
import Lax238815Proofs.PolyTimeIteration

/-!
# The verifier of a walk

A walk is a finite nonempty sequence of words whose first word passes a start test `I`, whose
consecutive words pass a step test `S`, and whose last word passes a final test `F`; every
test also reads the input `w`. The walk machine of `Lax238815Proofs.SpaceBridge.Program`
keeps one word and asks one verifier about the pair of the input and `c ++ true :: y`, where
`c` is the word it keeps and `y` the word it guessed. This file builds that verifier from the
three tests.

The word kept by the machine is the *code* `enc x` of a word `x`, in which every bit is
preceded by `false`, so that `enc x ++ true :: y` is the pair of `x` and `y`. The empty word
`x` stands for the start and for the end of the walk, and a word `b :: c`, for any bit `b`,
for the word `c` of the walk. The bit `b` is never tested, so every word of the walk has two
codes. The verifier accepts if the guessed word is a code `enc x'` and the step from `x` to
`x'` is allowed by the three tests (`stepTest`). It is computable in polynomial time
(`polyTime_verifier`), and the walk machine has a path that leaves the empty word and first
returns to it at its end (`Wins`) exactly if there is a walk (`wins_iff_walk`).
-/

namespace Lax238815Proofs.SpaceBridge

open Lax434930.PolynomialTime Lax434930.Certificates Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

/-- The code of a word: every bit is preceded by `false`. -/
def enc (x : Word) : Word := x.flatMap fun b => [false, b]

/-- The pair of two words is the code of the first, the separator `true`, and the second. -/
lemma pair_eq_enc (x y : Word) : pair x y = enc x ++ true :: y := pair_eq x y

/-- The code of a word is twice as long as the word. -/
lemma enc_length (x : Word) : (enc x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (false :: b :: enc x).length = _
    simp only [List.length_cons, ih]
    omega

/-- The code of a word that is not empty is not empty. -/
lemma enc_cons_ne_nil (b : Bool) (x : Word) : enc (b :: x) ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [enc_length] at this
  simp at this

/-- A word is recovered from its code followed by the separator. -/
lemma pairFst_enc (x : Word) : pairFst (enc x ++ [true]) = x := by
  rw [← pair_eq_enc]
  exact pairFst_pair x []

variable (I S F : Word → Bool)

/-- The test of a step of the walk machine on the input `w`, from the word with code `enc s`
to the word with code `enc x`: from the start to a first word of the walk that passes the
start test, from a word of the walk to a next word such that the two pass the step test, and
from a word of the walk that passes the final test to the end. A word `b :: c` stands for the
word `c` of the walk, for any bit `b`. -/
def stepTest (w : Word) : Word → Word → Bool
  | [], [] => false
  | [], _ :: d => I (pair w d)
  | _ :: c, [] => F (pair w c)
  | _ :: c, _ :: d => S (pair w (pair c d))

/-- The verifier of the walk machine: on the pair of `w` and the pair of `s` and `y`, it
accepts if `y` is the code of a word `x` and the step from `s` to `x` is allowed. -/
def verifier (z : Word) : Bool :=
  decide (enc (pairFst (pairSnd (pairSnd z) ++ [true])) = pairSnd (pairSnd z)) &&
    stepTest I S F (pairFst z) (pairFst (pairSnd z)) (pairFst (pairSnd (pairSnd z) ++ [true]))

/-- The verifier accepts the pair of `w` and `enc s ++ true :: y` exactly if `y` is the code
of a word `x` such that the step from `s` to `x` is allowed. -/
lemma verifier_eq_true_iff (w s y : Word) :
    verifier I S F (pair w (enc s ++ true :: y)) = true ↔
      ∃ x, y = enc x ∧ stepTest I S F w s x = true := by
  rw [← pair_eq_enc]
  simp only [verifier, pairSnd_pair, pairFst_pair, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁.symm, h₂⟩
  · rintro ⟨x, rfl, h⟩
    rw [pairFst_enc]
    exact ⟨rfl, h⟩

variable {I S F}

/-- If the three tests are computable in polynomial time, so is the verifier of the walk
machine. -/
theorem polyTime_verifier (hI : PolyTime fun z => [I z]) (hS : PolyTime fun z => [S z])
    (hF : PolyTime fun z => [F z]) : PolyTime fun z => [verifier I S F z] := by
  have hw : PolyTime pairFst := polyTime_pairFst
  have hu : PolyTime pairSnd := polyTime_pairSnd
  have hs : PolyTime fun z => pairFst (pairSnd z) := polyTime_pairFst_comp hu
  have hy : PolyTime fun z => pairSnd (pairSnd z) := polyTime_pairSnd_comp hu
  have hx : PolyTime fun z => pairFst (pairSnd (pairSnd z) ++ [true]) :=
    polyTime_pairFst_comp (polyTime_append_const hy [true])
  have hwf : PolyTime fun z =>
      [decide (enc (pairFst (pairSnd (pairSnd z) ++ [true])) = pairSnd (pairSnd z))] :=
    polyTime_decide_eq (polyTime_flatMap_comp hx fun b => [false, b]) hy
  have hsE : PolyTime fun z => [(pairFst (pairSnd z)).head?.isNone] :=
    polyTime_comp hs (polyTime_headTest fun o => o.isNone)
  have hxE : PolyTime fun z => [(pairFst (pairSnd (pairSnd z) ++ [true])).head?.isNone] :=
    polyTime_comp hx (polyTime_headTest fun o => o.isNone)
  have hst : PolyTime fun z => (pairFst (pairSnd z)).tail := polyTime_comp hs polyTime_tail
  have hxt : PolyTime fun z => (pairFst (pairSnd (pairSnd z) ++ [true])).tail :=
    polyTime_comp hx polyTime_tail
  have hIc : PolyTime fun z =>
      [I (pair (pairFst z) (pairFst (pairSnd (pairSnd z) ++ [true])).tail)] :=
    polyTime_comp (polyTime_pair hw hxt) hI
  have hFc : PolyTime fun z => [F (pair (pairFst z) (pairFst (pairSnd z)).tail)] :=
    polyTime_comp (polyTime_pair hw hst) hF
  have hSc : PolyTime fun z => [S (pair (pairFst z) (pair (pairFst (pairSnd z)).tail
      (pairFst (pairSnd (pairSnd z) ++ [true])).tail))] :=
    polyTime_comp (polyTime_pair hw (polyTime_pair hst hxt)) hS
  have hT : PolyTime fun z => [stepTest I S F (pairFst z) (pairFst (pairSnd z))
      (pairFst (pairSnd (pairSnd z) ++ [true]))] := by
    refine polyTime_of_eq (polyTime_cond hsE (polyTime_cond hxE (polyTime_const [false]) hIc)
      (polyTime_cond hxE hFc hSc)) fun z => ?_
    generalize pairFst (pairSnd z) = s
    generalize pairFst (pairSnd (pairSnd z) ++ [true]) = x
    rcases s with _ | ⟨a, s⟩ <;> rcases x with _ | ⟨b, x⟩ <;> simp [stepTest]
  refine polyTime_of_eq (polyTime_cond hwf hT (polyTime_const [false])) fun z => ?_
  by_cases h : enc (pairFst (pairSnd (pairSnd z) ++ [true])) = pairSnd (pairSnd z) <;>
    simp [verifier, h]

variable (I S F)

/-- A step of the walk machine with the verifier of a walk, from the code of `s`: the guessed
word is the code of a word `x` with `2 * |x| ≤ G` such that the step from `s` to `x` is
allowed. -/
lemma step_iff (G : ℕ) (w s y : Word) :
    WalkMachine.Step (verifier I S F) G w (enc s) y ↔
      ∃ x, y = enc x ∧ 2 * x.length ≤ G ∧ stepTest I S F w s x = true := by
  unfold WalkMachine.Step
  rw [verifier_eq_true_iff]
  constructor
  · rintro ⟨hl, x, rfl, h⟩
    exact ⟨x, rfl, by rwa [enc_length] at hl, h⟩
  · rintro ⟨x, rfl, hl, h⟩
    exact ⟨by rwa [enc_length], x, rfl, h⟩

/-- The rest of a walk on the input `w` after the word `c`: the words `cs` have length at
most `B`, consecutive words of `c :: cs` pass the step test, and the last word passes the
final test. -/
private def WalkFrom (B : ℕ) (w c : Word) (cs : List Word) : Prop :=
  (∀ d ∈ cs, d.length ≤ B) ∧
    List.IsChain (fun c d => S (pair w (pair c d)) = true) (c :: cs) ∧
    F (pair w ((c :: cs).getLast (List.cons_ne_nil c cs))) = true

/-- The rest of a walk after the word `c` is a path of the walk machine from a code of `c` to
the empty word. -/
private lemma wins_of_walkFrom (B : ℕ) (w : Word) : ∀ (cs : List Word) (c : Word) (b : Bool),
    WalkFrom S F B w c cs →
    Wins (WalkMachine.Step (verifier I S F) (2 * B + 2) w) (cs.length + 1) (enc (b :: c))
  | [], c, b, ⟨_, _, hF⟩ =>
    .last ((step_iff I S F _ w (b :: c) []).mpr ⟨[], rfl, by simp, by simpa [stepTest] using hF⟩)
  | d :: cs, c, b, ⟨hl, hc, hF⟩ => by
    rw [List.isChain_cons_cons] at hc
    refine .step ((step_iff I S F _ w (b :: c) _).mpr ⟨false :: d, rfl, ?_, ?_⟩)
      (enc_cons_ne_nil false d) (wins_of_walkFrom B w cs d false ⟨fun x hx =>
        hl x (List.mem_cons_of_mem _ hx), hc.2, by simpa [List.getLast_cons_cons] using hF⟩)
    · have := hl d (by simp)
      simp only [List.length_cons]
      omega
    · simpa [stepTest] using hc.1

/-- A path of the walk machine from a code of a word `c` to the empty word gives the rest of
a walk after `c`. -/
private lemma walkFrom_of_wins (B : ℕ) (w : Word) {k : ℕ} {r : Word}
    (h : Wins (WalkMachine.Step (verifier I S F) (2 * B + 2) w) k r) :
    ∀ (b : Bool) (c : Word), r = enc (b :: c) → ∃ cs, WalkFrom S F B w c cs := by
  induction h with
  | @last r hr =>
    rintro b c rfl
    obtain ⟨x, hx, -, ht⟩ := (step_iff I S F _ w (b :: c) []).mp hr
    cases x with
    | nil => exact ⟨[], by simp, List.isChain_singleton _, by simpa [stepTest] using ht⟩
    | cons a x => exact absurd hx.symm (enc_cons_ne_nil a x)
  | @step r y k hr hy _ ih =>
    rintro b c rfl
    obtain ⟨x, rfl, hlen, ht⟩ := (step_iff I S F _ w (b :: c) y).mp hr
    cases x with
    | nil => exact absurd rfl hy
    | cons a d =>
      obtain ⟨cs, hl, hc, hF⟩ := ih a d rfl
      refine ⟨d :: cs, ?_, List.isChain_cons_cons.mpr ⟨by simpa [stepTest] using ht, hc⟩,
        by simpa [List.getLast_cons_cons] using hF⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.length_cons] at hlen
        omega
      · exact hl x hx

/-- With the verifier of a walk and guessed words of length at most `2 * B + 2`, the walk
machine has a path that leaves the empty word and first returns to it at its end (`Wins`)
exactly if there is a walk through words of length at most `B`. -/
theorem wins_iff_walk (B : ℕ) (w : Word) :
    (∃ k, Wins (WalkMachine.Step (verifier I S F) (2 * B + 2) w) k []) ↔
      ∃ cs : List Word, ∃ h : cs ≠ [], (∀ c ∈ cs, c.length ≤ B) ∧
        I (pair w (cs.head h)) = true ∧
        cs.IsChain (fun c d => S (pair w (pair c d)) = true) ∧
        F (pair w (cs.getLast h)) = true := by
  constructor
  · rintro ⟨k, hk⟩
    cases hk with
    | last hr =>
      obtain ⟨x, hx, -, ht⟩ := (step_iff I S F _ w [] []).mp hr
      cases x with
      | nil => simp [stepTest] at ht
      | cons a x => exact absurd hx.symm (enc_cons_ne_nil a x)
    | @step _ y k hr hy hk =>
      obtain ⟨x, rfl, hlen, ht⟩ := (step_iff I S F _ w [] y).mp hr
      cases x with
      | nil => exact absurd rfl hy
      | cons a d =>
        obtain ⟨cs, hl, hc, hF⟩ := walkFrom_of_wins I S F B w hk a d rfl
        refine ⟨d :: cs, List.cons_ne_nil d cs, ?_, by simpa [stepTest] using ht, hc, hF⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [List.length_cons] at hlen
          omega
        · exact hl x hx
  · rintro ⟨cs, h, hl, hI, hc, hF⟩
    cases cs with
    | nil => exact absurd rfl h
    | cons d cs =>
      refine ⟨cs.length + 1 + 1, .step ((step_iff I S F _ w [] _).mpr
        ⟨false :: d, rfl, ?_, by simpa [stepTest] using hI⟩) (enc_cons_ne_nil false d)
        (wins_of_walkFrom I S F B w cs d false
          ⟨fun x hx => hl x (List.mem_cons_of_mem _ hx), hc, hF⟩)⟩
      have := hl d (by simp)
      simp only [List.length_cons]
      omega

end Lax238815Proofs.SpaceBridge
