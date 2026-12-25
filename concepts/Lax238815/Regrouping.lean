import Lax238815.ScottNormalForm
import Lax238815.QuantifierElimination

/-!
---
title: From the output of Step 4 to Scott normal form
type: observation
---
After renaming and regrouping, the output of Step 4 reads
$\forall x \forall y\, \chi \land \bigwedge_{i < m} \forall x \exists y\,
\eta_i$ with $\chi$ and $\eta_i$ quantifier-free. Over domains with at least
two elements, $\forall x \exists y\, \eta_i$ is equivalent to
$\forall x \exists y\, (x \neq y \land \chi_i)$ for
$\chi_i := \eta_i(x, x) \lor \eta_i(x, y)$. Replacing the former by the latter
and adding one such conjunct with $\chi_m := \top$, which rules out one-element
models, yields Scott normal form.

Step 4 is the elimination of nested quantifiers, and its output is the
conjunction of $\forall x \forall y\, \varphi_0$ and of the sentences set aside.
Renaming turns the variables $u, v$ of a sentence set aside into $x, y$: it
does nothing if $v$ is $y$, and it swaps the two variables otherwise.
Regrouping collects $\varphi_0$ and the universal halves
$\eta \to \mathrm{P}_{\theta}(u)$ of the sentences set aside, in their order,
into $\chi$; the existential halves $\mathrm{P}_{\theta}(u) \to \eta$ are the
$\eta_i$. That the output reads as stated says that $\chi$ and the $\eta_i$ are
quantifier-free and that the two sentences have the same models. The formula
$\eta(x, x)$ is $\eta$ with $y$ replaced by $x$. The existential conjuncts of
the result are indexed from $0$, and the conjunct $\top$ comes last. That the
replacement yields Scott normal form says that the result is in Scott normal
form, has no one-element models, and has the same models as the regrouped
output over domains with at least two elements; hence Step 4 as a whole is
faithful, as the proof announces at its start. The claims are stated for every
run of the replacements of Step 4; structures are finite and non-empty.
-/

namespace Lax238815.Regrouping

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.FaithfulSteps Lax238815.QuantifierElimination

variable {ν κ μ : Type}

/-- A term with the two variables swapped. -/
def swapTerm : Term κ → Term κ
  | .var v => .var (other v)
  | .const c => .const c

/-- An atom with the two variables swapped. -/
def swapAtom : Atom μ κ → Atom μ κ
  | .eq s t => .eq (swapTerm s) (swapTerm t)
  | .ord o s t => .ord o (swapTerm s) (swapTerm t)
  | .rel P ts => .rel P (ts.map swapTerm)

/-- A formula with the two variables swapped. -/
def swap : Formula μ κ → Formula μ κ
  | .verum => .verum
  | .atom a => .atom (swapAtom a)
  | .neg φ => .neg (swap φ)
  | .and φ ψ => .and (swap φ) (swap ψ)
  | .or φ ψ => .or (swap φ) (swap ψ)
  | .ex v φ => .ex (other v) (swap φ)
  | .all v φ => .all (other v) (swap φ)
  | .exGe n v φ => .exGe n (other v) (swap φ)

/-- Renaming the variables `u, v` into `x, y`, where `u` is the variable other
than `v`. -/
def rename (v : Var) (ξ : Formula μ κ) : Formula μ κ :=
  match v with
  | .x => swap ξ
  | .y => ξ

/-- A term with `y` replaced by `x`. -/
def diagTerm : Term κ → Term κ
  | .var _ => .var .x
  | .const c => .const c

/-- An atom with `y` replaced by `x`. -/
def diagAtom : Atom μ κ → Atom μ κ
  | .eq s t => .eq (diagTerm s) (diagTerm t)
  | .ord o s t => .ord o (diagTerm s) (diagTerm t)
  | .rel P ts => .rel P (ts.map diagTerm)

/-- `η(x, x)`: a quantifier-free formula `η` with `y` replaced by `x`. A
quantified subformula is left as it is. -/
def diag : Formula μ κ → Formula μ κ
  | .verum => .verum
  | .atom a => .atom (diagAtom a)
  | .neg φ => .neg (diag φ)
  | .and φ ψ => .and (diag φ) (diag ψ)
  | .or φ ψ => .or (diag φ) (diag ψ)
  | .ex v φ => .ex v φ
  | .all v φ => .all v φ
  | .exGe n v φ => .exGe n v φ

/-- `χᵢ := ηᵢ(x, x) ∨ ηᵢ(x, y)`. -/
def distinct (η : Formula μ κ) : Formula μ κ := .or (diag η) η

/-- Over domains with at least two elements, `∀x∃y η` is equivalent to
`∀x∃y (x ≠ y ∧ (η(x, x) ∨ η(x, y)))`, for a quantifier-free `η`. -/
axiom two_elements {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (𝔄 : Struct μ κ A)
    (η : Formula μ κ) (hη : η.QuantifierFree) :
    𝔄.Models (.all .x (.ex .y η)) ↔
      𝔄.Models (.all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (distinct η))))

/-- The universal half `η → P_θ(u)` of a sentence set aside, renamed. -/
def univHalf (p : Var × Formula (Name ν κ) κ) : Formula (Name ν κ) κ :=
  rename p.1 (Formula.imp p.2 (fresh p.1 p.2))

/-- `ηᵢ`: the existential half `P_θ(u) → η` of a sentence set aside,
renamed. -/
def exHalf (p : Var × Formula (Name ν κ) κ) : Formula (Name ν κ) κ :=
  rename p.1 (Formula.imp (fresh p.1 p.2) p.2)

/-- `χ`: the conjunction of `φ₀` and of the universal halves. -/
def chi (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)) :
    Formula (Name ν κ) κ :=
  Formula.bigAnd (φ₀ :: l.map univHalf)

/-- The output of Step 4 after renaming and regrouping:
`∀x∀y χ ∧ ⋀ᵢ ∀x∃y ηᵢ`. -/
def regrouped (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)) :
    Formula (Name ν κ) κ :=
  .and (.all .x (.all .y (chi φ₀ l)))
    (Formula.bigAnd (l.map fun p => .all .x (.ex .y (exHalf p))))

/-- The existential conjuncts of the result: `χᵢ` for every `ηᵢ`, and then
`⊤`. -/
def chis (l : List (Var × Formula (Name ν κ) κ)) : Fin (l.length + 1) → Formula (Name ν κ) κ :=
  fun i => if h : i.val < l.length then distinct (exHalf (l[i.val]'h)) else .verum

/-- After renaming and regrouping, the output reads `∀x∀y χ ∧ ⋀ᵢ ∀x∃y ηᵢ` with
`χ` and the `ηᵢ` quantifier-free. -/
axiom regrouped_quantifier_free (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    (chi φ₀ l).QuantifierFree ∧ ∀ p ∈ l, (exHalf p).QuantifierFree

/-- The regrouped sentence has the same models as the output: as `∀x∀y φ₀`
together with the sentences set aside. -/
axiom regrouped_models {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    (𝔄'.Models (.all .x (.all .y φ₀)) ∧ ModelsAside 𝔄' l) ↔ 𝔄'.Models (regrouped φ₀ l)

/-- The result is in Scott normal form. -/
axiom yields_normal_form (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    IsNormalForm O (chi φ₀ l) (chis l)

/-- Over domains with at least two elements, the result has the same models
as the regrouped output. -/
axiom same_models {A : Type} [Finite A] (h2 : 2 ≤ Nat.card A) (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    𝔄'.Models (regrouped φ₀ l) ↔ 𝔄'.Models (scott (chi φ₀ l) (chis l))

/-- The result has no one-element models. -/
axiom no_one_element_model {A : Type} [Finite A] (h1 : Nat.card A = 1) (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄' : Struct (Name ν κ) κ A) :
    ¬ 𝔄'.Models (scott (chi φ₀ l) (chis l))

/-- Step 4 is faithful: its input has an ordered model with a given domain of
at least two elements if and only if the result has one. -/
axiom step_four_faithful (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    Faithful (fun A => ModelOn O A φ)
      (fun (_ : Unit) A => ModelOn O A (scott (chi φ₀ l) (chis l)))

end Lax238815.Regrouping
