import Lax238815.NondeterministicSpace
import Lax238815Proofs.Savitch.SpaceMonotone
import Lax238815Proofs.Savitch.ExponentialBound
import Lax434930Proofs.SavitchProofs.Savitch

/-!
# Nondeterministic exponential space is contained in exponential space

The inclusion `NExpSpace ⊆ ExpSpace` for machines with a read-only input tape and one work
tape. It is the instance of Savitch's theorem of lax-434930 at a space-constructible
exponential bound: the bound `2 ^ p(n)` of a nondeterministic machine is first enlarged to
the constructible bound `s(n) = 2 ^ (p(n) + 2 * n + 1) + 1` of
`Lax238815Proofs.Savitch.ExponentialBound`, and the deterministic bound `c * s(n) ^ 2` given
by Savitch's theorem is then enlarged to `2 ^ q(n)` for a polynomial `q`.
-/

namespace Lax238815Proofs

open Lax238815.DecisionProblems
open Lax238815Proofs.Savitch.SpaceMonotone Lax238815Proofs.Savitch.ExponentialBound

/--
---
conclusion: Lax238815.NondeterministicSpace.nondeterministic_space
---
A nondeterministic machine with space `2 ^ p(n)` also has the larger, space-constructible
space bound `s(n) = 2 ^ (p(n) + 2 * n + 1) + 1`. Savitch's theorem then gives a deterministic
machine with space `c * s(n) ^ 2`, which is at most `2 ^ q(n)` for a polynomial `q`.
-/
theorem NondeterministicSpace : NEXPSPACE ⊆ EXPSPACE := by
  rintro A ⟨p, hA⟩
  obtain ⟨s, hs, hp, hlog, hbound⟩ := exists_constructible p
  obtain ⟨c, _, hD⟩ :=
    Lax434930Proofs.SavitchProofs.savitch s hs hlog A (nspace_mono hp hA)
  obtain ⟨q, hq⟩ := hbound c
  exact ⟨q, dspace_mono hq hD⟩

end Lax238815Proofs
