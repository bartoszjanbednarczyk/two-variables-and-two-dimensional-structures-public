import Lax238815.TreeFormula
import Lax238815.Machines
import Lax238815.SentenceCodes
import Lax238815.PolynomialTime

/-!
---
title: Runs of alternating machines in configuration trees
type: lemma
---
We encode runs in *expansions* of the configuration tree $\mathfrak{A}$, that
is, in $\mathfrak{A}$ with further unary predicates. Let $\mathcal{M}$ be an
alternating Turing machine with a single tape, working in time $2^{n^k}$ on
inputs of length $n$, for some $k \geq 1$. There are a
constant $r$, a set $\sigma_{\mathrm{aux}}$ of unary predicates, and a
polynomial-time procedure computing, from an input $u$ of length $n$, an
$\mathrm{FO}^2$-sentence $\varphi_{\mathcal{M},u}$ over
$\sigma_{\mathrm{enc}} \cup \sigma_{\mathrm{aux}}$ such that, for
$N := n^k + r$, these are equivalent: (i) $\mathcal{M}$ accepts $u$; (ii) some
expansion of $\mathfrak{A}$ by $\sigma_{\mathrm{aux}}$ satisfies
$\varphi_{\mathrm{tree}} \land \varphi_{\mathcal{M},u}$; (iii)
$\varphi_{\mathrm{tree}} \land \varphi_{\mathcal{M},u}$ has a finite model in
which $\downarrow^{+}$ is transitive.

Here $\mathfrak{A}$ is the $N$-configuration tree, and expansions are defined
together with it. The procedure is a
polynomial-time computable function from words over the letters of
$\mathcal{M}$ to codes of sentences, for some numbering of the predicate
names. It is stated for the sentence
$\varphi_{\mathrm{tree}} \land \varphi_{\mathcal{M},u}$, whose two conjuncts
share the symbols of $\sigma_{\mathrm{enc}}$. The lemma is modelled on Theorem 5
of Kieroński, *On the Complexity of the Two-Variable Guarded Fragment with
Transitive Guards* (2006).
-/

namespace Lax238815.Runs

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.Machines
open Lax238815.SentenceCodes Lax238815.PolynomialTime

/-- (ii): some expansion of the `N`-configuration tree by `σ_aux` satisfies
`φ_tree ∧ θ`. -/
def TreeExpansion {α : Type} (N : ℕ) (θ : Fm α) : Prop :=
  ∃ P : α → Cell N → Prop, (expandBy (configTree N) P).Models (.and (phiTree N) θ)

/-- (iii): `φ_tree ∧ θ` has a finite model in which `↓⁺` is transitive. -/
def TransitiveModel {α : Type} (N : ℕ) (θ : Fm α) : Prop :=
  ∃ (B : Type) (_ : Finite B) (_ : Nonempty B) (𝔅 : Struct (Name α) Empty B),
    (∀ a b c : B, 𝔅.rel .desc [a, b] → 𝔅.rel .desc [b, c] → 𝔅.rel .desc [a, c]) ∧
      𝔅.Models (.and (phiTree N) θ)

/-- Lemma 5.3. The sentence `φ_{M,u}` is `F u`, `σ_aux` is the finite type
`α`, and `e` numbers the predicate names. -/
axiom runs (M : ATM) (k : ℕ) (hk : 1 ≤ k) (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
    ∃ (r : ℕ) (α : Type) (_ : Finite α) (F : List M.Letter → Fm α) (e : Name α → ℕ),
      Function.Injective e ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (Formula.and (phiTree (u.length ^ k + r)) (F u)))) ∧
      ∀ u : List M.Letter,
        F u ∈ (FO2 ∅ : Set (Fm α)) ∧
        (F u).preds ⊆ sigEnc (u.length ^ k + r) ∪ sigAux ∧
        (M.Accepts u ↔ TreeExpansion (u.length ^ k + r) (F u)) ∧
        (TreeExpansion (u.length ^ k + r) (F u) ↔ TransitiveModel (u.length ^ k + r) (F u))

end Lax238815.Runs
