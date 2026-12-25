import Mathlib.Logic.Equiv.Basic

/-!
---
title: An order with two neighbours swapped
type: definition
---
For elements $a, b$ with $\mathrm{S}(a, b)$, the order $\preceq^{ab}$ is
$\preceq$ with $a$ and $b$ swapped, and $\mathrm{S}^{ab}$ is its successor.

The relation $\preceq^{ab}$ is defined for every binary relation $\preceq$ and
all elements $a, b$: it compares two elements as $\preceq$ compares them after
exchanging $a$ and $b$. Its successor $\mathrm{S}^{ab}$ is taken where it is
used.
-/

namespace Lax238815.SwappedOrder

open Classical in
/-- `⪯^{ab}`: the order `⪯` with `a` and `b` swapped. -/
noncomputable def swapped {A : Type} (le : A → A → Prop) (a b : A) : A → A → Prop :=
  fun c d => le (Equiv.swap a b c) (Equiv.swap a b d)

end Lax238815.SwappedOrder
