import Lax238815.RunFormula

/-!
---
title: Accepting runs over configuration trees
type: lemma
---
In the setting of Appendix B, where $\mathcal{M}$ is a normalised machine
working in time $c \cdot 2^{n^k}$ for a constant $c$, $u$ is an input of length
$n$, and $\mathfrak{A}$ is the $\mathrm{N}$-configuration tree for
$\mathrm{N} = n^k + r$, with the constant $r$ such that $n < 2^{\mathrm{N}}$ and
every computation path of $\mathcal{M}$ on $u$ has fewer than $2^{\mathrm{N}}$
steps: $\mathcal{M}$ accepts $u$ if and only if some expansion of $\mathfrak{A}$ by
$\sigma_{\mathrm{aux}}$ satisfies $\varphi_{\mathcal{M},u}$.

The lemma is stated for a normalised machine and every $\mathrm{N}$ with
$n < 2^{\mathrm{N}}$ such that every computation path on $u$ has fewer than
$2^{\mathrm{N}}$ steps. These are the two properties that the paper states for
$\mathrm{N} = n^k + r$; the time bound itself is not assumed. The state
$q_{\mathrm{rej}}$ and the order of the transitions, on which
$\varphi_{\mathcal{M},u}$ depends, are those of the normalisation.
-/

namespace Lax238815.RunsTree

open Lax238815.Semantics Lax238815.ConfigurationTree Lax238815.Machines
open Lax238815.RunFormula

/-- Lemma B.1. -/
axiom runs_tree (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j < 2 ^ N) :
    M.Accepts u ↔
      ∃ P : Aux M → Cell N → Prop,
        (expandBy (configTree N) P).Models (phiRun M t₁ t₂ rej u N)

end Lax238815.RunsTree
