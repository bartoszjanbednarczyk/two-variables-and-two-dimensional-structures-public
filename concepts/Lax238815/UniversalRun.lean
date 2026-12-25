import Lax238815.RunFormula
import Lax238815.UniversalSentences

/-!
---
title: The sentence describing runs is universal
type: observation
---
By construction, $\varphi_{M,u}$ is universal, equality-free, and uses
$\downarrow^{+}$ only negatively, namely in antecedents of implications,
directly or within $\mathrm{Next}$ and $\mathrm{Down}$.

This holds for every machine, any two functions in place of the order
$t^1_{q,a}, t^2_{q,a}$ of its transitions, every choice of the state
$q_{\mathrm{rej}}$, every input and every $\mathrm{N}$. That $\downarrow^{+}$
occurs in antecedents of implications explains why it occurs only negatively,
and is not a statement.
-/

namespace Lax238815.UniversalRun

open Lax238815.Syntax Lax238815.ConfigurationTree Lax238815.Machines
open Lax238815.RunFormula Lax238815.UniversalSentences

/-- The sentence `φ_{M,u}` is universal, equality-free, and uses `↓⁺` only
negatively. -/
axiom universal_run (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (u : List M.Letter) (N : ℕ) :
    Universal (phiRun M t₁ t₂ rej u N) ∧ EqualityFree (phiRun M t₁ t₂ rej u N) ∧
      OnlyNegatively .desc (phiRun M t₁ t₂ rej u N)

end Lax238815.UniversalRun
