import Lax238815.Machines
import Lax238815.TreeFormula

/-!
---
title: The sentence encoding accepting runs
type: definition
---
Let $\mathcal{M}$ be a normalised machine and $u = u_0 \cdots u_{n-1}$ an
input. Configurations are described by unary predicates $\mathrm{A}_a$ for
letters $a$, $\mathrm{Q}_q$ for states $q$, and $\mathrm{H}$, which form
$\sigma_{\mathrm{aux}}$: every cell carries the predicate of its letter, and
the cell under the head also carries $\mathrm{H}$ and the predicate of the
state. With the navigation macros
$$\mathrm{Next}(x, y) = x \downarrow^{+} y \land \mathrm{D}(x) = \mathrm{D}(y)
\land \mathrm{C}(y) = \mathrm{C}(x) + 1, \qquad
\mathrm{Down}(x, y) = x \downarrow^{+} y \land
\mathrm{D}(y) = \mathrm{D}(x) + 1 \land \mathrm{C}(y) = \mathrm{C}(x),$$
the sentence $\varphi_{\mathcal{M},u}$ is the conjunction of
$\Phi_1, \ldots, \Phi_8$, of $\Phi^{\exists}_{q,a}$ for all existential $q$ and
letters $a$, and of $\Phi^{\forall}_{q,a}$ for all universal $q$ and letters
$a$, where:

- $\Phi_1 = \forall x \bigvee_{a} \big( \mathrm{A}_a(x) \land
  \bigwedge_{\hat{a} \neq a} \neg\mathrm{A}_{\hat{a}}(x) \big)$;
- $\Phi_2 = \forall x \forall y\, \big( (x \downarrow^{+} y \land
  \mathrm{D}(x) = \mathrm{D}(y)) \to \neg(\mathrm{H}(x) \land \mathrm{H}(y))
  \big)$;
- $\Phi_3 = \forall x\, \big( (\mathrm{H}(x) \leftrightarrow \bigvee_{q}
  \mathrm{Q}_q(x)) \land \bigwedge_{q \neq \hat{q}} \neg(\mathrm{Q}_q(x) \land
  \mathrm{Q}_{\hat{q}}(x)) \big)$;
- $\Phi_4 = \forall x\, \big( (\mathrm{D}(x) = 0 \land \mathrm{C}(x) = 0) \to
  (\mathrm{H}(x) \land \mathrm{Q}_{q_0}(x)) \big)$;
- $\Phi_5 = \bigwedge_{i < n} \forall x\, \big( (\mathrm{D}(x) = 0 \land
  \mathrm{C}(x) = i) \to \mathrm{A}_{u_i}(x) \big)$;
- $\Phi_6 = \forall x\, \big( (\mathrm{D}(x) = 0 \land \mathrm{C}(x) \geq n)
  \to \mathrm{A}_{\sqcup}(x) \big)$;
- $\Phi_7 = \forall x \forall y\, \big( (\mathrm{Down}(x, y) \land
  \neg\mathrm{H}(x)) \to \bigwedge_{a} (\mathrm{A}_a(x) \leftrightarrow
  \mathrm{A}_a(y)) \big)$;
- $\psi_{(q', a', +1)}(y) = \mathrm{A}_{a'}(y) \land \mathrm{C}(y) \neq
  2^{\mathrm{N}} - 1 \land \forall x\, \big( \mathrm{Next}(y, x) \to
  (\mathrm{H}(x) \land \mathrm{Q}_{q'}(x)) \big)$ and
  $\psi_{(q', a', -1)}(y) = \mathrm{A}_{a'}(y) \land \mathrm{C}(y) \neq 0 \land
  \forall x\, \big( \mathrm{Next}(x, y) \to (\mathrm{H}(x) \land
  \mathrm{Q}_{q'}(x)) \big)$;
- $\Phi^{\exists}_{q,a} = \forall x \forall y\, \big( (\mathrm{A}_a(x) \land
  \mathrm{Q}_q(x) \land \mathrm{H}(x) \land \mathrm{Down}(x, y) \land
  \mathrm{L}(y)) \to (\psi_{t^1}(y) \lor \psi_{t^2}(y)) \big)$;
- $\Phi^{\forall}_{q,a} = \forall x \forall y\, \big( (\mathrm{A}_a(x) \land
  \mathrm{Q}_q(x) \land \mathrm{H}(x) \land \mathrm{Down}(x, y)) \to
  ((\mathrm{L}(y) \to \psi_{t^1}(y)) \land (\neg\mathrm{L}(y) \to
  \psi_{t^2}(y))) \big)$, with $t^i = t^i_{q,a}$;
- $\Phi_8 = \forall x\, \neg\mathrm{Q}_{q_{\mathrm{rej}}}(x)$.

The signature $\sigma_{\mathrm{aux}}$ is introduced in the paper in the text
just before this passage; its predicates are defined here. The comparisons, the
one that the paper displays for $\mathrm{C}(y) = \mathrm{C}(x) + 1$ included, are
the formulas defined with the sentence for configuration trees. What
$\mathrm{Next}$ and $\mathrm{Down}$ mean in the configuration tree is not a
statement. The sentence is defined for every machine, normalised or not, with
the order $t^1, t^2$ of the transitions, for which any two functions may be
given, the state $q_{\mathrm{rej}}$ and the number $\mathrm{N}$ as arguments.
Conjunctions and disjunctions over letters and states follow their numbering. A
comparison with a constant $\ell \geq 2^{\mathrm{N}}$ reads $\ell$ modulo
$2^{\mathrm{N}}$; none occurs when $n < 2^{\mathrm{N}}$.
-/

namespace Lax238815.RunFormula

open Lax238815.Syntax Lax238815.ConfigurationTree Lax238815.TreeFormula
open Lax238815.Machines

/-- The predicates of `σ_aux`: `A a` for letters, `Q q` for states, and `H`. -/
inductive Aux (M : ATM)
  | A (a : M.Letter)
  | Q (q : M.State)
  | H

variable {M : ATM}

/-- The atom `A_a(t)`. -/
def letter (a : M.Letter) (t : Term Empty) : Fm (Aux M) := unary (.aux (.A a)) t

/-- The atom `Q_q(t)`. -/
def state (q : M.State) (t : Term Empty) : Fm (Aux M) := unary (.aux (.Q q)) t

/-- The atom `H(t)`. -/
def head (t : Term Empty) : Fm (Aux M) := unary (.aux .H) t

/-- `Next(s, t)`: `t` is the next cell after `s`. -/
def next {α : Type} (N : ℕ) (s t : Term Empty) : Fm α :=
  .and (.and (desc s t) (valSame N .D s t)) (valSucc N .C s t)

/-- `Down(s, t)`: `t` has the position of `s` and lies in a child of its
configuration. -/
def down {α : Type} (N : ℕ) (s t : Term Empty) : Fm α :=
  .and (.and (desc s t) (valSucc N .D s t)) (valSame N .C t s)

/-- `Φ₁`: every cell carries exactly one letter. -/
def phi1 (M : ATM) : Fm (Aux M) :=
  .all .x (Formula.bigOr ((List.finRange M.numLetters).map fun a =>
    .and (letter a Term.x)
      (Formula.bigAnd (((List.finRange M.numLetters).filter fun a' => a' ≠ a).map fun a' =>
        .neg (letter a' Term.x)))))

/-- `Φ₂`: every configuration has at most one head. -/
def phi2 (M : ATM) (N : ℕ) : Fm (Aux M) :=
  .all .x (.all .y (Formula.imp
    (.and (desc Term.x Term.y) (valSame N .D Term.x Term.y))
    (.neg (.and (head Term.x) (head Term.y)))))

/-- `Φ₃`: exactly the head cells carry a state, one each. -/
def phi3 (M : ATM) : Fm (Aux M) :=
  .all .x (.and
    (Formula.iff (head Term.x)
      (Formula.bigOr ((List.finRange M.numStates).map fun q => state q Term.x)))
    (Formula.bigAnd ((List.finRange M.numStates).flatMap fun q =>
      ((List.finRange M.numStates).filter fun q' => q ≠ q').map fun q' =>
        .neg (.and (state q Term.x) (state q' Term.x)))))

/-- `Φ₄`: the first cell of the root configuration carries the head in the
initial state. -/
def phi4 (M : ATM) (N : ℕ) : Fm (Aux M) :=
  .all .x (Formula.imp
    (.and (valEq N .D 0 Term.x) (valEq N .C 0 Term.x))
    (.and (head Term.x) (state M.init Term.x)))

/-- `Φ₅`: the cells `0, …, n - 1` of the root configuration carry the
input. -/
def phi5 (M : ATM) (u : List M.Letter) (N : ℕ) : Fm (Aux M) :=
  Formula.bigAnd (List.ofFn fun i : Fin u.length =>
    .all .x (Formula.imp
      (.and (valEq N .D 0 Term.x) (valEq N .C i.val Term.x))
      (letter (u.get i) Term.x)))

/-- `Φ₆`: the other cells of the root configuration are blank. -/
def phi6 (M : ATM) (u : List M.Letter) (N : ℕ) : Fm (Aux M) :=
  .all .x (Formula.imp
    (.and (valEq N .D 0 Term.x) (valGe N .C u.length Term.x))
    (letter M.blank Term.x))

/-- `Φ₇`: cells not under the head keep their letters in both child
configurations. -/
def phi7 (M : ATM) (N : ℕ) : Fm (Aux M) :=
  .all .x (.all .y (Formula.imp
    (.and (down N Term.x Term.y) (.neg (head Term.x)))
    (Formula.bigAnd ((List.finRange M.numLetters).map fun a =>
      Formula.iff (letter a Term.x) (letter a Term.y)))))

/-- `ψ_t(y)`: `y` looks like the formerly scanned cell after applying the
transition `t`. -/
def psi (N : ℕ) : M.Transition → Fm (Aux M)
  | (q', a', .right) =>
      .and
        (.and (letter a' Term.y) (.neg (valEq N .C (2 ^ N - 1) Term.y)))
        (.all .x (Formula.imp (next N Term.y Term.x) (.and (head Term.x) (state q' Term.x))))
  | (q', a', .left) =>
      .and
        (.and (letter a' Term.y) (.neg (valEq N .C 0 Term.y)))
        (.all .x (Formula.imp (next N Term.x Term.y) (.and (head Term.x) (state q' Term.x))))

/-- `A_a(x) ∧ Q_q(x) ∧ H(x) ∧ Down(x, y)`. -/
def scans (N : ℕ) (q : M.State) (a : M.Letter) : Fm (Aux M) :=
  .and (.and (.and (letter a Term.x) (state q Term.x)) (head Term.x)) (down N Term.x Term.y)

/-- `Φ^∃_{q,a}`: the left child configuration arises by `t₁` or by `t₂`. -/
def phiEx (N : ℕ) (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) : Fm (Aux M) :=
  .all .x (.all .y (Formula.imp
    (.and (scans N q a) (unary .L Term.y))
    (.or (psi N t₁) (psi N t₂))))

/-- `Φ^∀_{q,a}`: the left child configuration arises by `t₁` and the right one
by `t₂`. -/
def phiAll (N : ℕ) (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) : Fm (Aux M) :=
  .all .x (.all .y (Formula.imp
    (scans N q a)
    (.and
      (Formula.imp (unary .L Term.y) (psi N t₁))
      (Formula.imp (.neg (unary .L Term.y)) (psi N t₂)))))

/-- `Φ₈`: no cell carries the rejecting state. -/
def phi8 (M : ATM) (rej : M.State) : Fm (Aux M) :=
  .all .x (.neg (state rej Term.x))

/-- The states of a given kind, in the order of their numbering. -/
def statesOf (M : ATM) (k : StateKind) : List M.State :=
  (List.finRange M.numStates).filter fun q =>
    match M.kind q, k with
    | .existential, .existential => true
    | .universal, .universal => true
    | .accepting, .accepting => true
    | .rejecting, .rejecting => true
    | _, _ => false

/-- The sentence `φ_{M,u}`, for the order `t₁`, `t₂` of the transitions, the
rejecting state `rej`, and the number `N`. -/
def phiRun (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (u : List M.Letter) (N : ℕ) : Fm (Aux M) :=
  .and
    (.and
      (Formula.bigAnd
        [phi1 M, phi2 M N, phi3 M, phi4 M N, phi5 M u N, phi6 M u N, phi7 M N, phi8 M rej])
      (Formula.bigAnd ((statesOf M .existential).flatMap fun q =>
        (List.finRange M.numLetters).map fun a => phiEx N q a (t₁ q a) (t₂ q a))))
    (Formula.bigAnd ((statesOf M .universal).flatMap fun q =>
      (List.finRange M.numLetters).map fun a => phiAll N q a (t₁ q a) (t₂ q a)))

end Lax238815.RunFormula
