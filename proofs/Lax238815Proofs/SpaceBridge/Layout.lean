import Lax238815Proofs.TimeBridge.Layout

/-!
# One more symbol in a layout

A layout of a bound `g` gives a layout of the bound `g + 1`: after the program, push one more
symbol. With the exponential layouts of `Lax238815Proofs.TimeBridge.Layout` this gives a
layout of `n ↦ 2 ^ p(n) + 2` for every polynomial `p`.
-/

namespace Lax238815Proofs.SpaceBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax238815Proofs.TimeBridge

noncomputable section

/-- A layout of `g` in `t` instructions gives a layout of `g + 1` in `t + 2` instructions:
run the program and push one more symbol. -/
def succLayout {g t : ℕ → ℕ} (L : Layout g t) :
    Layout (fun n => g n + 1) (fun n => t n + 2) where
  K := L.K
  σ := L.σ
  code := .seq L.code (.push (fun _ => L.out) (fun _ => ()))
  start := L.start
  out := L.out
  spec w bound hb := by
    obtain ⟨e, he, hout⟩ := L.spec w (bound - 1) (by omega)
    have hlen : (e.store L.out).length + 1 < bound := by
      have := he.good.2.2 L.out
      omega
    have he' := he.mono_bound (Nat.sub_le bound 1)
    have hg : Good w bound (pushed e L.out ()) := good_pushed he'.good.2 L.out () hlen
    exact ⟨pushed e L.out (), (ExecT.seq he' (.push e _ _ he'.good.2 hg)).weaken (by omega),
      by simp [pushed, hout, List.replicate_succ]⟩

/-- For every polynomial `p`, the function `n ↦ 2 ^ p(n) + 2` has a layout in
`2 ^ r(n) + 4` instructions, where `r` is the polynomial `ExpLayout.exponent p`. -/
def expLayoutAddTwo (p : Polynomial ℕ) :
    Layout (fun n => 2 ^ p.eval n + 2) (fun n => 2 ^ (ExpLayout.exponent p).eval n + 4) :=
  succLayout (succLayout (expLayout p))

end

end Lax238815Proofs.SpaceBridge
