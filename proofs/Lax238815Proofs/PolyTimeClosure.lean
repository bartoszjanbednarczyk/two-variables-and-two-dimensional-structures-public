import Lax238815Proofs.PolyTimeClosure.Frame

/-!
# Closure properties of polynomial-time computable functions on words

Functions on words computable in polynomial time, in the sense of
`Lax238815.PolynomialTime.PolyTime`, are closed under the following operations.

* Letter-to-word homomorphisms, filters, and all functions computed by sequential transducers
  (`polyTime_flatMap`, `polyTime_filter`, `polyTime_transduce`).
* Running a function on the letters of one kind of a word over a disjoint union and keeping
  the other letters (`polyTime_onLeft`), running two functions side by side on the same input
  (`polyTime_tagged`), and concatenation of the values (`polyTime_append`).
* Pairing with the encoding `Lax434930.Certificates.pair` of two binary words, and its two
  projections (`polyTime_pair`, `pairFst`, `pairSnd`); functions of two binary words computable
  in polynomial time (`PolyTime₂`).
* Definitions by cases on a condition decided in polynomial time (`polyTime_cond`,
  `polyTime_ite`, `polyTime_ite_of_mem_P`).

A language of binary words is in the class `P` of lax-434930 if and only if its characteristic
function is computable in polynomial time (`mem_P_iff_polyTime_decide`), and `P` is closed
under polynomial-time reductions (`mem_P_of_reduces`).

Alphabets are finite types. Where a function computable in polynomial time is given, its
input alphabet is finite for that reason and no instance is asked for. An output alphabet has
to be a finite type whenever letters of an output travel through the finite control of a
machine, which is the case in `polyTime_onLeft` and all that follows from it.
-/

namespace Lax238815Proofs.PolyTimeClosure

open Turing Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime Lax434930.Certificates
open Lax238815Proofs.PolyTimeBasics

variable {Γ Δ Ω : Type}

/-! ### Names for composition and reducibility -/

/-- The composition of two functions computable in polynomial time is computable in
polynomial time. -/
theorem PolyTime.comp {f : List Γ → List Δ} {g : List Δ → List Ω} (hg : PolyTime g)
    (hf : PolyTime f) : PolyTime (g ∘ f) :=
  polyTime_comp hf hg

/-- A function that agrees everywhere with a function computable in polynomial time is
computable in polynomial time. -/
theorem PolyTime.congr {f g : List Γ → List Δ} (hf : PolyTime f) (h : ∀ w, f w = g w) :
    PolyTime g :=
  polyTime_of_eq hf h

/-- Every set of words over a finite alphabet reduces to itself in polynomial time. -/
theorem Reduces.refl [Fintype Γ] (A : Set (List Γ)) : Reduces A A :=
  reduces_refl A

/-- Polynomial-time reducibility is transitive. -/
theorem Reduces.trans {A : Set (List Γ)} {B : Set (List Δ)} {C : Set (List Ω)}
    (h₁ : Reduces A B) (h₂ : Reduces B C) : Reduces A C :=
  reduces_trans h₁ h₂

/-- If a set reduces to another in polynomial time, then so does its complement to the
complement of the other, by the same function. -/
theorem Reduces.compl {A : Set (List Γ)} {B : Set (List Δ)} (h : Reduces A B) :
    Reduces Aᶜ Bᶜ := by
  obtain ⟨f, hf, hAB⟩ := h
  exact ⟨f, hf, fun w => not_congr (hAB w)⟩

/-- The preimage of a set under a function computable in polynomial time reduces to the set
in polynomial time. -/
theorem reduces_preimage {f : List Γ → List Δ} (hf : PolyTime f) (B : Set (List Δ)) :
    Reduces (f ⁻¹' B) B :=
  ⟨f, hf, fun _ => Iff.rfl⟩

/-- Chains of polynomial-time reductions can be written with `calc`. -/
instance instTransReduces :
    Trans (Reduces : Set (List Γ) → Set (List Δ) → Prop)
      (Reduces : Set (List Δ) → Set (List Ω) → Prop) Reduces :=
  ⟨reduces_trans⟩

/-- A set that is hard for a class is hard for every smaller class. -/
theorem Hard.mono {C C' : Set Language} {B : Set (List Γ)} (hB : Hard C B) (hC : C' ⊆ C) :
    Hard C' B :=
  fun A hA => hB A (hC hA)

/-- If a set of words over any alphabet is hard for a class and reduces in polynomial time to
a second set, then the second set is hard for the class. -/
theorem Hard.of_reduces {C : Set Language} {A : Set (List Γ)} {B : Set (List Δ)}
    (hA : Hard C A) (h : Reduces A B) : Hard C B :=
  fun L hL => reduces_trans (hA L hL) h

/-- If a language is complete for a class and reduces in polynomial time to a language of
the class, then that language is complete for the class. -/
theorem complete_of_reduces {C : Set Language} {A B : Language} (hA : Complete C A)
    (h : Reduces A B) (hB : B ∈ C) : Complete C B :=
  ⟨hB, Hard.of_reduces hA.2 h⟩

/-- Two languages of a class that reduce to each other in polynomial time are both complete
for the class as soon as one of them is. -/
theorem complete_iff_of_reduces {C : Set Language} {A B : Language} (hAB : Reduces A B)
    (hBA : Reduces B A) (hA : A ∈ C) (hB : B ∈ C) : Complete C A ↔ Complete C B :=
  ⟨fun h => complete_of_reduces h hAB hB, fun h => complete_of_reduces h hBA hA⟩

/-! ### Homomorphisms and other functions computed by transducers -/

/-- Replacing every letter of a word over a finite alphabet by a word (a homomorphism of free
monoids) is computable in polynomial time. -/
theorem polyTime_flatMap [Fintype Γ] (h : Γ → List Δ) : PolyTime (List.flatMap h) :=
  polyTime_of_eq
    (polyTime_comp polyTime_reverse (polyTime_flatMap_reverse fun x => (h x).reverse))
    fun w => by simp [List.reverse_flatMap, Function.comp_def]

/-- Applying a homomorphism of free monoids to the value of a function computable in
polynomial time is computable in polynomial time. -/
theorem polyTime_flatMap_comp [Fintype Δ] {f : List Γ → List Δ} (hf : PolyTime f)
    (h : Δ → List Ω) : PolyTime (fun w => (f w).flatMap h) :=
  (polyTime_comp hf (polyTime_flatMap h) :)

/-- Applying a partial map to every letter of a word over a finite alphabet and dropping the
letters where it is undefined is computable in polynomial time. -/
theorem polyTime_filterMap [Fintype Γ] (g : Γ → Option Δ) : PolyTime (List.filterMap g) :=
  polyTime_of_eq (polyTime_flatMap fun x => (g x).toList) fun w =>
    (List.filterMap_eq_flatMap_toList g w).symm

/-- Keeping the letters of a word over a finite alphabet that satisfy a predicate is
computable in polynomial time. -/
theorem polyTime_filter [Fintype Γ] (p : Γ → Bool) : PolyTime (List.filter p) :=
  polyTime_of_eq (polyTime_filterMap fun x => if p x then some x else none) fun w => by
    induction w with
    | nil => rfl
    | cons x xs ih => cases hx : p x <;> simp [hx, ih]

/-- Replacing every letter by a one-letter word is applying a map to every letter. -/
theorem flatMap_singleton_eq_map (h : Γ → Δ) (w : List Γ) :
    w.flatMap (fun x => [h x]) = w.map h := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Writing the length of a word over a finite alphabet in unary is computable in polynomial
time. -/
theorem polyTime_length_unary [Fintype Γ] (a : Δ) :
    PolyTime (fun w : List Γ => List.replicate w.length a) :=
  polyTime_of_eq (polyTime_map fun _ => a) fun _ => List.map_const'

/-- Removing the first letter of a word over a finite alphabet is computable in polynomial
time. -/
theorem polyTime_tail [Fintype Γ] : PolyTime (List.tail : List Γ → List Γ) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun _ _ => true)
    (fun s x => if s then [x] else []) (fun _ => []) false) fun w => ?_
  cases w with
  | nil => rfl
  | cons x xs => simp [transduce_of_absorbing]

/-- Removing the first `n` letters of a word over a finite alphabet is computable in
polynomial time. -/
theorem polyTime_drop [Fintype Γ] (n : ℕ) : PolyTime (List.drop n : List Γ → List Γ) := by
  induction n with
  | zero => exact polyTime_of_eq polyTime_id fun w => by simp
  | succ n ih => exact polyTime_of_eq (polyTime_comp ih polyTime_tail) fun w => by simp

/-- The word consisting of the first letter of a word over a finite alphabet, if any, is
computable in polynomial time. -/
theorem polyTime_head [Fintype Γ] : PolyTime (fun w : List Γ => w.head?.toList) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun _ _ => true)
    (fun s x => if s then [] else [x]) (fun _ => []) false) fun w => ?_
  cases w with
  | nil => rfl
  | cons x xs => simp [transduce_of_absorbing]

/-! ### Running a machine on a part of the input -/

/-- If `f` is computable in polynomial time, then so is the function on words over a disjoint
union of two alphabets that sends a word `u` to `f` of the word of its letters of the first
kind, followed by the word of its letters of the second kind. The interleaving of the two
kinds in `u` is lost. -/
theorem polyTime_onLeft [Fintype Δ] [Fintype Ω] {f : List Γ → List Δ} (hf : PolyTime f) :
    PolyTime (fun u : List (Γ ⊕ Ω) => (f (lefts u)).map Sum.inl ++ (rights u).map Sum.inr) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  have hf₁ : PolyTime (fun w : List (Option Γ) => (f (w.reverse.filterMap id)).reverse) :=
    polyTime_comp (polyTime_comp (polyTime_comp polyTime_reverse (polyTime_filterMap id)) hf)
      polyTime_reverse
  have hraw := polyTime_onLeft_reverse (Ω := Option Ω) none none hf₁
  have hdec := polyTime_flatMap
    (Sum.elim (fun d => [Sum.inl d]) (fun o => o.toList.map Sum.inr) : Δ ⊕ Option Ω → List (Δ ⊕ Ω))
  refine polyTime_of_eq (polyTime_comp (polyTime_comp
    (polyTime_map (Sum.map some some : Γ ⊕ Ω → Option Γ ⊕ Option Ω)) hraw) hdec) fun u => ?_
  simp [List.flatMap_map, Function.comp_def, flatMap_singleton_eq_map]

/-- If `f` is computable in polynomial time, then so is the function on words over a disjoint
union of two alphabets that sends a word `u` to the word of its letters of the first kind,
followed by `f` of the word of its letters of the second kind. The interleaving of the two
kinds in `u` is lost. -/
theorem polyTime_onRight [Fintype Δ] [Fintype Ω] {f : List Γ → List Δ} (hf : PolyTime f) :
    PolyTime (fun u : List (Ω ⊕ Γ) => (lefts u).map Sum.inl ++ (f (rights u)).map Sum.inr) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  have h₁ := polyTime_onLeft (Ω := Ω) hf
  have hfil : PolyTime (fun u : List (Ω ⊕ Δ) => (lefts u).map Sum.inl ++
      ((rights u).map Sum.inr : List (Ω ⊕ Δ))) :=
    polyTime_of_eq (polyTime_onLeft (Ω := Δ) (polyTime_id (Γ := Ω))) fun u => rfl
  refine polyTime_of_eq (polyTime_comp (polyTime_comp (polyTime_comp
    (polyTime_map (Sum.swap : Ω ⊕ Γ → Γ ⊕ Ω)) h₁) (polyTime_map Sum.swap)) hfil) fun u => ?_
  simp [Function.comp_def]

/-- Writing every letter twice, once of each kind, and keeping the letters of the first kind
gives the word back. -/
theorem lefts_flatMap_both (w : List Γ) :
    lefts (w.flatMap fun x => [(Sum.inl x : Γ ⊕ Γ), Sum.inr x]) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Writing every letter twice, once of each kind, and keeping the letters of the second kind
gives the word back. -/
theorem rights_flatMap_both (w : List Γ) :
    rights (w.flatMap fun x => [(Sum.inl x : Γ ⊕ Γ), Sum.inr x]) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Two functions computable in polynomial time can be run side by side on the same input:
the word consisting of the value of the first, in letters of the first kind, followed by the
value of the second, in letters of the second kind, is computable in polynomial time. -/
theorem polyTime_tagged [Fintype Δ] [Fintype Ω] {f : List Γ → List Δ} {g : List Γ → List Ω}
    (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => (f w).map Sum.inl ++ ((g w).map Sum.inr : List (Δ ⊕ Ω))) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  have hdup := polyTime_flatMap fun x : Γ => [(Sum.inl x : Γ ⊕ Γ), Sum.inr x]
  have h₁ := polyTime_onLeft (Ω := Γ) hg
  have h₂ := polyTime_onLeft (Ω := Ω) hf
  refine polyTime_of_eq (polyTime_comp (polyTime_comp (polyTime_comp hdup h₁)
    (polyTime_map (Sum.swap : Ω ⊕ Γ → Γ ⊕ Ω))) h₂) fun w => ?_
  simp [lefts_flatMap_both, rights_flatMap_both, Function.comp_def]

/-! ### Concatenation -/

/-- The concatenation of the values of two functions computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_append [Fintype Δ] {f g : List Γ → List Δ} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (fun w => f w ++ g w) :=
  polyTime_of_eq (polyTime_comp (polyTime_tagged hf hg) (polyTime_map (Sum.elim id id)))
    fun w => by simp [Function.comp_def]

/-- Putting a fixed word in front of the value of a function computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_const_append [Fintype Δ] (c : List Δ) {f : List Γ → List Δ}
    (hf : PolyTime f) : PolyTime (fun w => c ++ f w) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  exact polyTime_append (polyTime_const c) hf

/-- Putting a fixed word behind the value of a function computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_append_const [Fintype Δ] {f : List Γ → List Δ} (hf : PolyTime f)
    (c : List Δ) : PolyTime (fun w => f w ++ c) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  exact polyTime_append hf (polyTime_const c)

/-- Putting a fixed letter in front of the value of a function computable in polynomial time
is computable in polynomial time. -/
theorem polyTime_cons [Fintype Δ] (a : Δ) {f : List Γ → List Δ} (hf : PolyTime f) :
    PolyTime (fun w => a :: f w) :=
  polyTime_const_append [a] hf

/-- Keeping the first `n` letters of a word over a finite alphabet is computable in
polynomial time. -/
theorem polyTime_take [Fintype Γ] (n : ℕ) : PolyTime (List.take n : List Γ → List Γ) := by
  induction n with
  | zero => exact polyTime_of_eq (polyTime_const (Γ := Γ) ([] : List Γ)) fun w => by simp
  | succ n ih =>
      refine polyTime_of_eq (polyTime_append polyTime_head (polyTime_comp polyTime_tail ih))
        fun w => ?_
      cases w <;> simp

/-! ### Pairs of binary words -/

/-- The encoding of a pair of binary words: every bit of the first word preceded by `0`, then
`1`, then the second word. -/
theorem pair_eq (x y : Word) :
    pair x y = x.flatMap (fun b => [false, b]) ++ true :: y := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [pair, ih]

/-- The encoding of the pair of the values of two functions computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_pair {f g : List Γ → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => pair (f w) (g w)) :=
  polyTime_of_eq
    (polyTime_append (polyTime_flatMap_comp hf fun b => [false, b]) (polyTime_cons true hg))
    fun w => (pair_eq (f w) (g w)).symm

/-- The three phases of reading the encoding of a pair: before a marker bit, before a bit of
the first word, and inside the second word. -/
inductive Phase
  | tag
  | bit
  | rest
  deriving DecidableEq

/-- There are three phases. -/
instance Phase.instFintype : Fintype Phase :=
  ⟨{.tag, .bit, .rest}, fun s => by cases s <;> simp⟩

/-- The phase after reading one more bit of the encoding of a pair. -/
def Phase.next : Phase → Bool → Phase
  | .tag, false => .bit
  | .tag, true => .rest
  | .bit, _ => .tag
  | .rest, _ => .rest

/-- What the first projection writes on a bit: the bit, if it is a bit of the first word. -/
def Phase.fstOut : Phase → Bool → Word
  | .bit, b => [b]
  | _, _ => []

/-- What the second projection writes on a bit: the bit, if it is a bit of the second
word. -/
def Phase.sndOut : Phase → Bool → Word
  | .rest, b => [b]
  | _, _ => []

/-- The first word of an encoded pair. On words that do not encode a pair, the bits at the
positions of the first word, as far as the encoding can be read. -/
def pairFst : Word → Word :=
  transduce Phase.next Phase.fstOut (fun _ => []) .tag

/-- The second word of an encoded pair. On words that do not encode a pair: the word is read
in blocks of two bits, and the result is what follows the first bit `1` at the start of a
block, or the empty word if there is none. -/
def pairSnd : Word → Word :=
  transduce Phase.next Phase.sndOut (fun _ => []) .tag

/-- The first projection recovers the first word of an encoded pair. -/
@[simp] theorem pairFst_pair (x y : Word) : pairFst (pair x y) = x := by
  induction x with
  | nil =>
      simp only [pairFst, pair, transduce_cons, Phase.next, Phase.fstOut, List.nil_append]
      rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
      simp [Phase.fstOut]
  | cons b x ih =>
      have h := ih
      simp only [pairFst] at h ⊢
      simp [pair, Phase.next, Phase.fstOut, h]

/-- The second projection recovers the second word of an encoded pair. -/
@[simp] theorem pairSnd_pair (x y : Word) : pairSnd (pair x y) = y := by
  induction x with
  | nil =>
      simp only [pairSnd, pair, transduce_cons, Phase.next, Phase.sndOut, List.nil_append]
      rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
      have h : Phase.sndOut .rest = fun b => [b] := rfl
      simp [h]
  | cons b x ih =>
      have h := ih
      simp only [pairSnd] at h ⊢
      simp [pair, Phase.next, Phase.sndOut, h]

/-- The first projection of encoded pairs is computable in polynomial time. -/
theorem polyTime_pairFst : PolyTime pairFst :=
  polyTime_transduce _ _ _ _

/-- The second projection of encoded pairs is computable in polynomial time. -/
theorem polyTime_pairSnd : PolyTime pairSnd :=
  polyTime_transduce _ _ _ _

/-- The first projection is computable in polynomial time and recovers the first word of
every encoded pair. -/
theorem pairFst_spec : PolyTime pairFst ∧ ∀ x y, pairFst (pair x y) = x :=
  ⟨polyTime_pairFst, pairFst_pair⟩

/-- The second projection is computable in polynomial time and recovers the second word of
every encoded pair. -/
theorem pairSnd_spec : PolyTime pairSnd ∧ ∀ x y, pairSnd (pair x y) = y :=
  ⟨polyTime_pairSnd, pairSnd_pair⟩

/-- The first projection of the value of a function computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_pairFst_comp {f : List Γ → Word} (hf : PolyTime f) :
    PolyTime (fun w => pairFst (f w)) :=
  (polyTime_comp hf polyTime_pairFst :)

/-- The second projection of the value of a function computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_pairSnd_comp {f : List Γ → Word} (hf : PolyTime f) :
    PolyTime (fun w => pairSnd (f w)) :=
  (polyTime_comp hf polyTime_pairSnd :)

/-! ### Functions of two binary words -/

/-- The function `F` of two binary words is computable in polynomial time: as a function of
the encoding of the pair of its arguments, it is computable in polynomial time. -/
def PolyTime₂ (F : Word → Word → List Δ) : Prop :=
  PolyTime (fun z => F (pairFst z) (pairSnd z))

/-- A function of two binary words is computable in polynomial time if and only if some
function computable in polynomial time takes the encoding of every pair to the value at the
pair. -/
theorem polyTime₂_iff {F : Word → Word → List Δ} :
    PolyTime₂ F ↔ ∃ G : Word → List Δ, PolyTime G ∧ ∀ x y, G (pair x y) = F x y := by
  constructor
  · intro h
    exact ⟨_, h, fun x y => by simp⟩
  · rintro ⟨G, hG, hF⟩
    exact polyTime_of_eq (polyTime_comp (polyTime_pair polyTime_pairFst polyTime_pairSnd) hG)
      fun z => hF _ _

/-- A function computable in polynomial time, applied to the encoding of a pair, is a function
of two binary words computable in polynomial time. -/
theorem PolyTime₂.of_pair {G : Word → List Δ} (hG : PolyTime G) :
    PolyTime₂ (fun x y => G (pair x y)) :=
  polyTime₂_iff.2 ⟨G, hG, fun _ _ => rfl⟩

/-- Substituting functions computable in polynomial time for the two arguments of a function
of two binary words computable in polynomial time gives a function computable in polynomial
time. -/
theorem PolyTime₂.comp {F : Word → Word → List Δ} (hF : PolyTime₂ F) {f g : List Γ → Word}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => F (f w) (g w)) :=
  polyTime_of_eq (polyTime_comp (polyTime_pair hf hg) hF) fun w => by simp

/-- Substituting functions of two binary words computable in polynomial time for the two
arguments of such a function gives such a function. -/
theorem PolyTime₂.comp₂ {F : Word → Word → List Δ} (hF : PolyTime₂ F)
    {G₁ G₂ : Word → Word → Word} (h₁ : PolyTime₂ G₁) (h₂ : PolyTime₂ G₂) :
    PolyTime₂ (fun x y => F (G₁ x y) (G₂ x y)) :=
  PolyTime₂.comp hF h₁ h₂

/-- Applying a function computable in polynomial time to the value of a function of two
binary words computable in polynomial time gives such a function. -/
theorem PolyTime₂.postcomp {F : Word → Word → List Δ} (hF : PolyTime₂ F) {g : List Δ → List Ω}
    (hg : PolyTime g) : PolyTime₂ (fun x y => g (F x y)) :=
  (polyTime_comp hF hg :)

/-- The first argument, as a function of two binary words, is computable in polynomial
time. -/
theorem polyTime₂_fst : PolyTime₂ (fun x _ => x) :=
  polyTime_pairFst

/-- The second argument, as a function of two binary words, is computable in polynomial
time. -/
theorem polyTime₂_snd : PolyTime₂ (fun _ y => y) :=
  polyTime_pairSnd

/-- The encoding of pairs, as a function of two binary words, is computable in polynomial
time. -/
theorem polyTime₂_pair : PolyTime₂ pair :=
  PolyTime₂.of_pair polyTime_id

/-- A function computable in polynomial time, applied to the first argument, is a function of
two binary words computable in polynomial time. -/
theorem PolyTime₂.of_left {f : Word → List Δ} (hf : PolyTime f) : PolyTime₂ (fun x _ => f x) :=
  (polyTime_comp polyTime_pairFst hf :)

/-- A function computable in polynomial time, applied to the second argument, is a function
of two binary words computable in polynomial time. -/
theorem PolyTime₂.of_right {f : Word → List Δ} (hf : PolyTime f) : PolyTime₂ (fun _ y => f y) :=
  (polyTime_comp polyTime_pairSnd hf :)

/-- Applying a function computable in polynomial time to the first argument of a function of
two binary words computable in polynomial time gives such a function. -/
theorem PolyTime₂.left {F : Word → Word → List Δ} (hF : PolyTime₂ F) {f : Word → Word}
    (hf : PolyTime f) : PolyTime₂ (fun x y => F (f x) y) :=
  PolyTime₂.comp₂ hF (PolyTime₂.of_left hf) polyTime₂_snd

/-- Applying a function computable in polynomial time to the second argument of a function of
two binary words computable in polynomial time gives such a function. -/
theorem PolyTime₂.right {F : Word → Word → List Δ} (hF : PolyTime₂ F) {g : Word → Word}
    (hg : PolyTime g) : PolyTime₂ (fun x y => F x (g y)) :=
  PolyTime₂.comp₂ hF polyTime₂_fst (PolyTime₂.of_right hg)

/-- Exchanging the two arguments of a function of two binary words computable in polynomial
time gives such a function. -/
theorem PolyTime₂.swap {F : Word → Word → List Δ} (hF : PolyTime₂ F) :
    PolyTime₂ (fun x y => F y x) :=
  PolyTime₂.comp₂ hF polyTime₂_snd polyTime₂_fst

/-- Fixing the first argument of a function of two binary words computable in polynomial time
gives a function computable in polynomial time. -/
theorem PolyTime₂.fix_left {F : Word → Word → List Δ} (hF : PolyTime₂ F) (x : Word) :
    PolyTime (F x) :=
  PolyTime₂.comp hF (polyTime_const x) polyTime_id

/-- Fixing the second argument of a function of two binary words computable in polynomial
time gives a function computable in polynomial time. -/
theorem PolyTime₂.fix_right {F : Word → Word → List Δ} (hF : PolyTime₂ F) (y : Word) :
    PolyTime (fun x => F x y) :=
  PolyTime₂.comp hF polyTime_id (polyTime_const y)

/-- The concatenation of the values of two functions of two binary words computable in
polynomial time is such a function. -/
theorem PolyTime₂.append [Fintype Δ] {F G : Word → Word → List Δ} (hF : PolyTime₂ F)
    (hG : PolyTime₂ G) : PolyTime₂ (fun x y => F x y ++ G x y) :=
  polyTime_append hF hG

/-- The output of a nondeterministic polynomial-time procedure, as a function of the input
and of the run, is computable in polynomial time. -/
theorem polyTime₂_output (T : Procedure) : PolyTime₂ T.output :=
  PolyTime₂.of_pair T.polyTime

/-- The nondeterministic polynomial-time procedure that computes a given function of the
input and of the guessed bits, with a given bound on the number of guessed bits. -/
def procedureOf (F : Word → Word → Word) (hF : PolyTime₂ F) (bound : Polynomial ℕ) :
    Procedure where
  compute z := F (pairFst z) (pairSnd z)
  polyTime := hF
  bound := bound

/-- The output of the procedure built from a function of two binary words is the value of the
function. -/
@[simp] theorem procedureOf_output (F : Word → Word → Word) (hF : PolyTime₂ F)
    (bound : Polynomial ℕ) (x y : Word) : (procedureOf F hF bound).output x y = F x y := by
  simp [procedureOf, Procedure.output]

/-- The bound of the procedure built from a function of two binary words is the given one. -/
@[simp] theorem procedureOf_bound (F : Word → Word → Word) (hF : PolyTime₂ F)
    (bound : Polynomial ℕ) : (procedureOf F hF bound).bound = bound :=
  rfl

/-- The runs of the procedure built from a function of two binary words are the words of
length at most the bound. -/
theorem procedureOf_isRun (F : Word → Word → Word) (hF : PolyTime₂ F) (bound : Polynomial ℕ)
    (x y : Word) : (procedureOf F hF bound).IsRun x y ↔ y.length ≤ bound.eval x.length :=
  Iff.rfl

/-! ### Definitions by cases -/

/-- The test whether a binary word is the one-letter word `1`, with its answer written as a
one-letter word, is computable in polynomial time. -/
theorem polyTime_isTrue :
    PolyTime (fun l : Word => [decide (l = [true])]) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Option Bool)
    (fun s b => s.elim (some b) (fun _ => some false)) (fun _ _ => [])
    (fun s => [s == some true]) none) fun l => ?_
  have hbad : ∀ l : Word, transduce (σ := Option Bool)
      (fun s b => s.elim (some b) (fun _ => some false)) (fun _ _ => [])
      (fun s => [s == some true]) (some false) l = [false] := fun l => by
    rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
    simp
  rcases l with _ | ⟨_ | _, _ | ⟨c, l⟩⟩ <;> simp [hbad]

/-- The word that selects between two words: a bit, followed by the first word and the second
word in letters of two kinds. -/
def selector (b : Bool) (u v : List Δ) : List (Bool ⊕ (Δ ⊕ Δ)) :=
  Sum.inl b :: (u.map (fun d => Sum.inr (Sum.inl d)) ++ v.map (fun d => Sum.inr (Sum.inr d)))

/-- The state of the selecting transducer after one more letter: the bit, once it is read. -/
def selectStep : Option Bool → Bool ⊕ (Δ ⊕ Δ) → Option Bool
  | none, .inl b => some b
  | none, .inr _ => none
  | some b, _ => some b

/-- What the selecting transducer writes on a letter: the letter, if it belongs to the
selected word. -/
def selectOut : Option Bool → Bool ⊕ (Δ ⊕ Δ) → List Δ
  | some true, .inr (.inl d) => [d]
  | some false, .inr (.inr d) => [d]
  | _, _ => []

/-- The transducer that reads a selector word and writes the selected word. -/
def select : List (Bool ⊕ (Δ ⊕ Δ)) → List Δ :=
  transduce selectStep selectOut (fun _ => []) none

/-- Reading a selector word gives the first word if the bit is `1` and the second word
otherwise. -/
theorem select_selector (b : Bool) (u v : List Δ) :
    select (selector b u v) = if b then u else v := by
  cases b <;>
  · simp only [select, selector, transduce_cons, selectStep, selectOut, List.nil_append]
    rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
    simp [List.flatMap_map, selectOut]

/-- A definition by cases is computable in polynomial time: if `χ`, `f` and `g` are
computable in polynomial time, then so is the function with the value of `f` where `χ`
answers with the one-letter word `1`, and the value of `g` elsewhere. -/
theorem polyTime_cond [Fintype Δ] {χ : List Γ → Word} {f g : List Γ → List Δ}
    (hχ : PolyTime χ) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => if χ w = [true] then f w else g w) := by
  have hsel : PolyTime (select : List (Bool ⊕ (Δ ⊕ Δ)) → List Δ) := polyTime_transduce _ _ _ _
  refine polyTime_of_eq (polyTime_comp
    (polyTime_tagged (polyTime_comp hχ polyTime_isTrue) (polyTime_tagged hf hg)) hsel)
    fun w => ?_
  have h := select_selector (decide (χ w = [true])) (f w) (g w)
  simp only [selector, decide_eq_true_eq] at h
  simpa [Function.comp_def] using h

/-- A definition by cases for functions of two binary words: if `X`, `F` and `G` are
computable in polynomial time, then so is the function with the value of `F` where `X`
answers with the one-letter word `1`, and the value of `G` elsewhere. -/
theorem PolyTime₂.cond [Fintype Δ] {X : Word → Word → Word} {F G : Word → Word → List Δ}
    (hX : PolyTime₂ X) (hF : PolyTime₂ F) (hG : PolyTime₂ G) :
    PolyTime₂ (fun x y => if X x y = [true] then F x y else G x y) :=
  polyTime_cond hX hF hG

/-- A definition by cases on membership in a set is computable in polynomial time, if a
function computable in polynomial time answers with the one-letter word `1` exactly on the
words of the set. -/
theorem polyTime_ite [Fintype Δ] {S : Set (List Γ)} [DecidablePred (· ∈ S)] {χ : List Γ → Word}
    {f g : List Γ → List Δ} (hχ : PolyTime χ) (hS : ∀ w, χ w = [true] ↔ w ∈ S)
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => if w ∈ S then f w else g w) :=
  polyTime_of_eq (polyTime_cond hχ hf hg) fun w => by
    by_cases h : w ∈ S
    · simp [h, (hS w).2 h]
    · simp [h, mt (hS w).1 h]

/-! ### The class `P` -/

/-- A Boolean function on binary words is computable in polynomial time, with its value
encoded as a one-letter word, if and only if the function writing that word is computable in
polynomial time. -/
theorem computable_encodeBool_iff {c : Word → Bool} :
    Nonempty (TM2ComputableInPolyTime id Computability.encodeBool c) ↔
      PolyTime (fun w => [c w]) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨{ tm := h.tm
             inputAlphabet := h.inputAlphabet
             outputAlphabet := h.outputAlphabet
             time := h.time
             outputsFun := h.outputsFun }⟩
  · rintro ⟨h⟩
    exact ⟨{ tm := h.tm
             inputAlphabet := h.inputAlphabet
             outputAlphabet := h.outputAlphabet
             time := h.time
             outputsFun := h.outputsFun }⟩

/-- A language of binary words is in `P` if and only if some Boolean function that is true
exactly on the language is computable in polynomial time, as a function to one-letter
words. -/
theorem mem_P_iff {L : Language} :
    L ∈ P ↔ ∃ c : Word → Bool, (∀ w, c w = true ↔ w ∈ L) ∧ PolyTime (fun w => [c w]) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, computable_encodeBool_iff.1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, computable_encodeBool_iff.2 h⟩

/-- A language of binary words is in `P` if and only if its characteristic function, with
values the one-letter words `1` and `0`, is computable in polynomial time. -/
theorem mem_P_iff_polyTime_decide {L : Language} [DecidablePred (· ∈ L)] :
    L ∈ P ↔ PolyTime (fun w : Word => [decide (w ∈ L)]) := by
  rw [mem_P_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine polyTime_of_eq h fun w => ?_
    by_cases hw : w ∈ L
    · simp [hw, (hc w).2 hw]
    · have : c w = false := by simpa using mt (hc w).1 hw
      simp [hw, this]
  · intro h
    exact ⟨fun w => decide (w ∈ L), fun w => by simp, h⟩

/-- The characteristic function of a language in `P` is computable in polynomial time. -/
theorem polyTime_decide_of_mem_P {L : Language} [DecidablePred (· ∈ L)] (hL : L ∈ P) :
    PolyTime (fun w : Word => [decide (w ∈ L)]) :=
  mem_P_iff_polyTime_decide.1 hL

/-- A language in `P` has a characteristic function computable in polynomial time: a function
answering with the one-letter word `1` on the language and with the one-letter word `0`
elsewhere. -/
theorem exists_polyTime_char_of_mem_P {L : Language} (hL : L ∈ P) :
    ∃ χ : Word → Word, PolyTime χ ∧ (∀ w, w ∈ L → χ w = [true]) ∧
      (∀ w, w ∉ L → χ w = [false]) ∧ ∀ w, χ w = [true] ↔ w ∈ L := by
  classical
  refine ⟨fun w => [decide (w ∈ L)], polyTime_decide_of_mem_P hL, ?_, ?_, ?_⟩ <;>
    intro w <;> simp

/-- A language of binary words is in `P` if a function computable in polynomial time answers
with the one-letter word `1` exactly on the words of the language. -/
theorem mem_P_of_polyTime_char {L : Language} {χ : Word → Word} (hχ : PolyTime χ)
    (hL : ∀ w, χ w = [true] ↔ w ∈ L) : L ∈ P :=
  mem_P_iff.2 ⟨fun w => decide (χ w = [true]), fun w => by simp [hL],
    polyTime_comp hχ polyTime_isTrue⟩

/-- The class `P` is closed under polynomial-time reductions: a language that reduces in
polynomial time to a language in `P` is in `P`. -/
theorem mem_P_of_reduces {A B : Language} (h : Reduces A B) (hB : B ∈ P) : A ∈ P := by
  obtain ⟨f, ⟨hf⟩, hAB⟩ := h
  obtain ⟨c, hc, ⟨hM⟩⟩ := hB
  exact ⟨c ∘ f, fun w => (hc (f w)).trans (hAB w).symm, computableInPolyTime_comp hf hM⟩

/-- A language is in `P` if and only if it reduces in polynomial time to a language in
`P`. -/
theorem mem_P_iff_exists_reduces {A : Language} : A ∈ P ↔ ∃ B ∈ P, Reduces A B :=
  ⟨fun h => ⟨A, h, reduces_refl A⟩, fun ⟨_, hB, h⟩ => mem_P_of_reduces h hB⟩

/-- A definition by cases on membership in a language in `P` is computable in polynomial
time. -/
theorem polyTime_ite_of_mem_P [Fintype Δ] {L : Language} [DecidablePred (· ∈ L)] (hL : L ∈ P)
    {f g : Word → List Δ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => if w ∈ L then f w else g w) :=
  polyTime_ite (polyTime_decide_of_mem_P hL) (fun w => by simp) hf hg

/-- A definition by cases on membership of the value of a function computable in polynomial
time in a language in `P` is computable in polynomial time. -/
theorem polyTime_ite_comp_of_mem_P [Fintype Δ] {L : Language} [DecidablePred (· ∈ L)]
    (hL : L ∈ P) {t : List Γ → Word} (ht : PolyTime t) {f g : List Γ → List Δ}
    (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => if t w ∈ L then f w else g w) :=
  polyTime_of_eq
    (polyTime_cond (polyTime_comp ht (polyTime_decide_of_mem_P hL)) hf hg) fun w => by simp

end Lax238815Proofs.PolyTimeClosure
