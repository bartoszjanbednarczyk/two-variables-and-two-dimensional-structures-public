import Mathlib.Logic.Embedding.Basic
import Lax238815.Machines

/-!
---
title: Normalising the machine
type: claim
---
In the setting of Appendix B, where $\mathcal{M}$ works in time $2^{n^k}$ for
some $k \geq 1$ and $u$ is an input of length $n$: following
Kieroński, we assume without loss of generality that $q_0$ is the initial and
$q_{\mathrm{rej}}$ the only rejecting state, that every non-halting
configuration has exactly two successor configurations, and that the head
never moves left of its initial position; this affects the running time only
by a constant factor. We do not need his assumption that all paths halt in the
same step. Hence there is a constant $r$, which does not depend on $u$, such
that, for $\mathrm{N} := n^k + r$, we have
$n < 2^{\mathrm{N}}$, and every computation path of $\mathcal{M}$ on $u$ has
fewer than $2^{\mathrm{N}}$ steps. Thus every computation tree of
$\mathcal{M}$ on $u$ fits into the $\mathrm{N}$-configuration tree:
configurations at depth $d$ are those reached after $d$ steps, those at depth
$2^{\mathrm{N}} - 1$ are halting, and the head stays on the cells
$0, \ldots, 2^{\mathrm{N}} - 1$.

These are three statements. "Without loss of generality" says that for every
machine working in time $2^{n^k}$ there is a normalised machine working in
time $c \cdot 2^{n^k}$, for a constant $c$, that accepts the same inputs. The
normalised machine has its own states and letters; the letters of
$\mathcal{M}$ are embedded into its letters, and it accepts the image of a
word if and only if $\mathcal{M}$ accepts the word. The constant $r$ is stated
for every machine working in time $c \cdot 2^{n^k}$. The last statement is for
a normalised machine, an input $u$ and a number $\mathrm{N}$ with
$n < 2^{\mathrm{N}}$ such that every computation path on $u$ has fewer than
$2^{\mathrm{N}}$ steps: a configuration reached after $2^{\mathrm{N}} - 1$
steps is halting, and the head of every reached configuration is on one of
the cells $0, \ldots, 2^{\mathrm{N}} - 1$. That configurations at depth $d$
are those reached after $d$ steps says how the computation tree is placed in
the configuration tree, and is not a statement.
-/

namespace Lax238815.Normalisation

open Lax238815.Machines

/-- For `k ≥ 1` and every machine working in time `2^(n^k)` there is a normalised
machine, working in time `c · 2^(n^k)` for a constant `c`, that accepts the same
inputs: its letters contain those of `M` through the embedding `ι`, and it
accepts `ι(u)` if and only if `M` accepts `u`. -/
axiom normalisation (M : ATM) (k : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
    ∃ (M' : ATM) (ι : M.Letter ↪ M'.Letter)
      (t₁ t₂ : M'.State → M'.Letter → M'.Transition) (rej : M'.State) (c : ℕ),
      M'.Normal t₁ t₂ rej ∧
      M'.WorksInTime (fun n => c * 2 ^ (n ^ k)) ∧
      ∀ u : List M.Letter, M'.Accepts (u.map ι) ↔ M.Accepts u

/-- For `k ≥ 1` and a machine working in time `c · 2^(n^k)` there is a constant
`r`, which does not depend on the input `u`, such that, for `N = n^k + r`, we have
`n < 2^N`, and every computation path on `u` has fewer than `2^N` steps. -/
axiom steps_bound (M : ATM) (k c : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => c * 2 ^ (n ^ k)) :
    ∃ r : ℕ, ∀ u : List M.Letter,
      u.length < 2 ^ (u.length ^ k + r) ∧
      ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf →
        j < 2 ^ (u.length ^ k + r)

/-- If `|u| < 2^N` and every computation path of a normalised machine on `u` has
fewer than `2^N` steps, then its computation tree on `u` fits into the
`N`-configuration tree: the configurations reached after `2^N - 1` steps are
halting, and the head stays on the cells `0, …, 2^N - 1`. -/
axiom fits (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf → j < 2 ^ N)
    (j : ℕ) (conf : M.Config) (hconf : M.ReachIn j (M.initial u) conf) :
    (j = 2 ^ N - 1 → M.Halting conf.state) ∧ 0 ≤ conf.head ∧ conf.head < 2 ^ N

end Lax238815.Normalisation
