import Lax238815Proofs.TimeBridge.Counting

/-!
# Unary loops with instruction counts

Stack programs that move unary numbers between stacks, with their instruction counts:
`pour r src dst` empties the stack `src` and pushes `r` symbols onto `dst` for every symbol
removed, and `doubling ctr dbl tmp` doubles the height of the stack `dbl` once for every
symbol of the stack `ctr`. The programs use the finite state only for one bit: every probe
overwrites the whole state with `inj b`, so a caller must keep any other data on the stacks.
The state type is arbitrary, and the bit is written and read through a pair of maps `inj` and
`prj`.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open scoped Classical

noncomputable section

variable {K Γ τ : Type}

/-- Pushing a symbol onto a stack with room below the bound keeps the data within the
bound. -/
lemma good_pushed {w : Word} {bound : ℕ} {d : Data K Γ τ} (hd : Good w bound d) (k : K)
    (g : Γ) (hx : (d.store k).length + 1 < bound) : Good w bound (pushed d k g) := by
  refine ⟨hd.1, fun j => ?_⟩
  by_cases hj : j = k
  · subst j
    simpa [pushed] using hx
  · simpa [pushed, Function.update_of_ne hj] using hd.2 j

variable (inj : Bool → τ) (prj : τ → Bool) (u : Γ)

/-- Pop the stack `k` and record in the state whether it held a symbol. -/
def probe (k : K) : Command K Γ τ := .pop (fun _ => k) (fun _ v => inj v.isSome)

/-- Push `r` copies of the symbol `u` onto the stack `dst`. -/
def pushes (dst : K) : ℕ → Command K Γ τ
  | 0 => .skip
  | r + 1 => .seq (.push (fun _ => dst) (fun _ => u)) (pushes dst r)

/-- Empty the stack `src`, pushing `r` copies of `u` onto `dst` for every symbol removed. -/
def pour (r : ℕ) (src dst : K) : Command K Γ τ :=
  .seq (probe inj src) (.loop prj (.seq (pushes u dst r) (probe inj src)))

/-- For every symbol of the stack `ctr`, double the height of the unary stack `dbl`, using
the empty stack `tmp`. -/
def doubling (ctr dbl tmp : K) : Command K Γ τ :=
  .seq (probe inj ctr) (.loop prj
    (.seq (pour inj prj u 1 dbl tmp) (.seq (pour inj prj u 2 tmp dbl) (probe inj ctr))))

variable {inj prj u}

/-- The command `pushes u dst r` executes `2 * r + 1` instructions and puts `r` copies of
`u` on top of `dst`. -/
lemma pushes_spec (dst : K) (r : ℕ) (w : Word) (bound : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hb : (d.store dst).length + r < bound) :
    ∃ e, ExecT w bound (pushes u dst r) d e (2 * r + 1) ∧ e.state = d.state ∧
      e.inputHead = d.inputHead ∧ e.store dst = List.replicate r u ++ d.store dst ∧
      ∀ k, k ≠ dst → e.store k = d.store k := by
  induction r generalizing d with
  | zero => exact ⟨d, .skip d hd, rfl, rfl, by simp, fun _ _ => rfl⟩
  | succ r ih =>
    have hg : Good w bound (pushed d dst u) := good_pushed hd dst u (by omega)
    obtain ⟨e, he, hs, hi, hdst, hk⟩ := ih (pushed d dst u) hg (by simp [pushed]; omega)
    refine ⟨e, (ExecT.seq (.push d _ _ hd hg) he).weaken (by omega), hs, hi, ?_, ?_⟩
    · rw [hdst]
      simp [pushed, List.replicate_succ']
    · intro k hk'
      rw [hk k hk']
      simp [pushed, Function.update_of_ne hk']

/-- The loop of `pour`, entered with `m` rounds to go: it executes `m * (2 * r + 5)`
instructions, empties `src` and puts `r * m` copies of `u` on top of `dst`. -/
lemma pour_loop (hprj : ∀ b, prj (inj b) = b) (r : ℕ) (src dst : K) (hne : src ≠ dst)
    (w : Word) (bound : ℕ) (m : ℕ) (d : Data K Γ τ) (hd : Good w bound d)
    (hs : d.state = inj (decide (0 < m))) (hsrc : (d.store src).length = m - 1)
    (hb : (d.store dst).length + r * m < bound) :
    ∃ e, ExecT w bound (.loop prj (.seq (pushes u dst r) (probe inj src))) d e
        (m * (2 * r + 5)) ∧
      e.state = inj false ∧ e.inputHead = d.inputHead ∧ e.store src = [] ∧
      e.store dst = List.replicate (r * m) u ++ d.store dst ∧
      ∀ k, k ≠ src → k ≠ dst → e.store k = d.store k := by
  induction m generalizing d with
  | zero =>
    refine ⟨d, (ExecT.loop_false prj _ d hd (by rw [hs, hprj]; rfl)).weaken (Nat.zero_le _),
      by simpa using hs, rfl, ?_, by simp, fun _ _ _ => rfl⟩
    exact List.length_eq_zero_iff.mp (by simpa using hsrc)
  | succ m ih =>
    have hrm : r * (m + 1) = r * m + r := Nat.mul_succ r m
    obtain ⟨e₁, he₁, hs₁, hi₁, hdst₁, hk₁⟩ := pushes_spec (u := u) dst r w bound d hd
      (by rw [hrm] at hb; omega)
    let e₂ := popped e₁ src (fun _ v => inj v.isSome)
    have he₂ : ExecT w bound (probe inj src) e₁ e₂ 1 := .pop e₁ _ _ he₁.good.2
    have hsrc₁ : e₁.store src = d.store src := hk₁ src hne
    have hstate₂ : e₂.state = inj (decide (0 < m)) := by
      have hlen : (e₁.store src).length = m := by rw [hsrc₁, hsrc]; omega
      cases hl : e₁.store src with
      | nil => rw [hl] at hlen; simp [e₂, popped, hl, ← hlen]
      | cons x xs => rw [hl] at hlen; simp [e₂, popped, hl, ← hlen]
    have hsrc₂ : (e₂.store src).length = m - 1 := by
      simp [e₂, popped, hsrc₁, hsrc]
    have hdst₂ : e₂.store dst = List.replicate r u ++ d.store dst := by
      simp [e₂, popped, Function.update_of_ne (Ne.symm hne), hdst₁]
    obtain ⟨e, he, hse, hie, hsrce, hdste, hke⟩ := ih e₂ he₂.good.2 hstate₂ hsrc₂
      (by rw [hdst₂]; rw [hrm] at hb; simp only [List.length_append, List.length_replicate]
          omega)
    refine ⟨e, (ExecT.loop_true (by rw [hs, hprj]; simp) (ExecT.seq he₁ he₂) he).weaken ?_,
      hse, ?_, hsrce, ?_, ?_⟩
    · have : (m + 1) * (2 * r + 5) = m * (2 * r + 5) + (2 * r + 5) := Nat.succ_mul _ _
      omega
    · rw [hie]
      simpa [e₂, popped] using hi₁
    · rw [hdste, hdst₂, hrm, List.replicate_add, List.append_assoc]
    · intro k hks hkd
      rw [hke k hks hkd]
      simp [e₂, popped, Function.update_of_ne hks, hk₁ k hkd]

/-- The command `pour r src dst` executes at most `L * (2 * r + 5) + 2` instructions, where
`L` is the height of `src`; it empties `src` and puts `r * L` copies of `u` on top of
`dst`. -/
lemma pour_spec (hprj : ∀ b, prj (inj b) = b) (r : ℕ) (src dst : K) (hne : src ≠ dst)
    (w : Word) (bound : ℕ) (d : Data K Γ τ) (hd : Good w bound d)
    (hb : (d.store dst).length + r * (d.store src).length < bound) :
    ∃ e, ExecT w bound (pour inj prj u r src dst) d e
        ((d.store src).length * (2 * r + 5) + 2) ∧
      e.state = inj false ∧ e.inputHead = d.inputHead ∧ e.store src = [] ∧
      e.store dst = List.replicate (r * (d.store src).length) u ++ d.store dst ∧
      ∀ k, k ≠ src → k ≠ dst → e.store k = d.store k := by
  let e₁ := popped d src (fun _ v => inj v.isSome)
  have he₁ : ExecT w bound (probe inj src) d e₁ 1 := .pop d _ _ hd
  have hstate₁ : e₁.state = inj (decide (0 < (d.store src).length)) := by
    cases hl : d.store src <;> simp [e₁, popped, hl]
  have hdst₁ : e₁.store dst = d.store dst := by
    simp [e₁, popped, Function.update_of_ne (Ne.symm hne)]
  obtain ⟨e, he, hse, hie, hsrce, hdste, hke⟩ := pour_loop (u := u) hprj r src dst hne w bound
    (d.store src).length e₁ he₁.good.2 hstate₁ (by simp [e₁, popped]) (by rw [hdst₁]; exact hb)
  refine ⟨e, (ExecT.seq he₁ he).weaken (by omega), hse, by rw [hie]; rfl, hsrce,
    by rw [hdste, hdst₁], ?_⟩
  intro k hks hkd
  rw [hke k hks hkd]
  simp [e₁, popped, Function.update_of_ne hks]

/-- The loop of `doubling`, entered with `m` rounds to go and `a` symbols on `dbl`: it leaves
`2 ^ m * a` symbols on `dbl`, and its number `n` of instructions satisfies
`n + 16 * a ≤ 16 * (2 ^ m * a) + 9 * m`. -/
lemma doubling_loop (hprj : ∀ b, prj (inj b) = b) (ctr dbl tmp : K) (hcd : ctr ≠ dbl)
    (hct : ctr ≠ tmp) (hdt : dbl ≠ tmp) (w : Word) (bound : ℕ) (m a : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hs : d.state = inj (decide (0 < m)))
    (hctr : (d.store ctr).length = m - 1) (hdbl : d.store dbl = List.replicate a u)
    (htmp : d.store tmp = []) (hb : 2 ^ m * a < bound) :
    ∃ e n, ExecT w bound (.loop prj (.seq (pour inj prj u 1 dbl tmp)
        (.seq (pour inj prj u 2 tmp dbl) (probe inj ctr)))) d e n ∧
      n + 16 * a ≤ 16 * (2 ^ m * a) + 9 * m ∧
      e.state = inj false ∧ e.inputHead = d.inputHead ∧ e.store ctr = [] ∧
      e.store dbl = List.replicate (2 ^ m * a) u ∧ e.store tmp = [] ∧
      ∀ k, k ≠ ctr → k ≠ dbl → k ≠ tmp → e.store k = d.store k := by
  induction m generalizing d a with
  | zero =>
    refine ⟨d, 0, .loop_false prj _ d hd (by rw [hs, hprj]; rfl), by simp, by simpa using hs,
      rfl, ?_, by simpa using hdbl, htmp, fun _ _ _ _ => rfl⟩
    exact List.length_eq_zero_iff.mp (by simpa using hctr)
  | succ m ih =>
    have hpow : 2 ^ (m + 1) * a = 2 * (2 ^ m * a) := by ring
    have hle : a ≤ 2 ^ m * a := Nat.le_mul_of_pos_left _ (by positivity)
    -- pour `dbl` into `tmp`
    obtain ⟨e₁, he₁, hs₁, hi₁, hdbl₁, htmp₁, hk₁⟩ := pour_spec (u := u) hprj 1 dbl tmp hdt
      w bound d hd (by simp [htmp, hdbl]; omega)
    rw [hdbl, htmp] at htmp₁
    simp only [List.length_replicate, Nat.one_mul, List.append_nil] at htmp₁
    simp only [hdbl, List.length_replicate] at he₁
    -- pour `tmp` into `dbl`, two for one
    obtain ⟨e₂, he₂, hs₂, hi₂, htmp₂, hdbl₂, hk₂⟩ := pour_spec (u := u) hprj 2 tmp dbl
      (Ne.symm hdt) w bound e₁ he₁.good.2 (by simp [htmp₁, hdbl₁]; omega)
    rw [hdbl₁, htmp₁] at hdbl₂
    simp only [List.length_replicate, List.append_nil] at hdbl₂
    simp only [htmp₁, List.length_replicate] at he₂
    -- look at the counter
    let e₃ := popped e₂ ctr (fun _ v => inj v.isSome)
    have he₃ : ExecT w bound (probe inj ctr) e₂ e₃ 1 := .pop e₂ _ _ he₂.good.2
    have hctr₂ : e₂.store ctr = d.store ctr := by
      rw [hk₂ ctr hct hcd, hk₁ ctr hcd hct]
    have hstate₃ : e₃.state = inj (decide (0 < m)) := by
      have hlen : (e₂.store ctr).length = m := by rw [hctr₂, hctr]; omega
      cases hl : e₂.store ctr with
      | nil => rw [hl] at hlen; simp [e₃, popped, hl, ← hlen]
      | cons x xs => rw [hl] at hlen; simp [e₃, popped, hl, ← hlen]
    have hctr₃ : (e₃.store ctr).length = m - 1 := by
      simp [e₃, popped, hctr₂, hctr]
    have hdbl₃ : e₃.store dbl = List.replicate (2 * a) u := by
      simp [e₃, popped, Function.update_of_ne (Ne.symm hcd), hdbl₂]
    have htmp₃ : e₃.store tmp = [] := by
      simp [e₃, popped, Function.update_of_ne (Ne.symm hct), htmp₂]
    have hpow' : 2 ^ m * (2 * a) = 2 * (2 ^ m * a) := by ring
    obtain ⟨e, n, he, hn, hse, hie, hctre, hdble, htmpe, hke⟩ := ih (2 * a) e₃ he₃.good.2
      hstate₃ hctr₃ hdbl₃ htmp₃ (by rw [hpow']; omega)
    refine ⟨e, _, ExecT.loop_true (by rw [hs, hprj]; simp)
      (ExecT.seq he₁ (ExecT.seq he₂ he₃)) he, ?_, hse, ?_, hctre, ?_, htmpe, ?_⟩
    · rw [hpow'] at hn
      rw [hpow]
      omega
    · rw [hie]
      simp only [e₃, popped]
      rw [hi₂, hi₁]
    · rw [hdble, hpow', hpow]
    · intro k hkc hkd hkt
      rw [hke k hkc hkd hkt]
      simp only [e₃, popped, Function.update_of_ne hkc]
      rw [hk₂ k hkt hkd, hk₁ k hkd hkt]

/-- The command `doubling ctr dbl tmp`, run with `m` symbols on `ctr`, `a` symbols on `dbl`
and an empty `tmp`, leaves `2 ^ m * a` symbols on `dbl` and executes at most
`16 * (2 ^ m * a) + 9 * m + 2` instructions. -/
lemma doubling_spec (hprj : ∀ b, prj (inj b) = b) (ctr dbl tmp : K) (hcd : ctr ≠ dbl)
    (hct : ctr ≠ tmp) (hdt : dbl ≠ tmp) (w : Word) (bound : ℕ) (a : ℕ) (d : Data K Γ τ)
    (hd : Good w bound d) (hdbl : d.store dbl = List.replicate a u)
    (htmp : d.store tmp = []) (hb : 2 ^ (d.store ctr).length * a < bound) :
    ∃ e, ExecT w bound (doubling inj prj u ctr dbl tmp) d e
        (16 * (2 ^ (d.store ctr).length * a) + 9 * (d.store ctr).length + 2) ∧
      e.state = inj false ∧ e.inputHead = d.inputHead ∧ e.store ctr = [] ∧
      e.store dbl = List.replicate (2 ^ (d.store ctr).length * a) u ∧ e.store tmp = [] ∧
      ∀ k, k ≠ ctr → k ≠ dbl → k ≠ tmp → e.store k = d.store k := by
  let e₁ := popped d ctr (fun _ v => inj v.isSome)
  have he₁ : ExecT w bound (probe inj ctr) d e₁ 1 := .pop d _ _ hd
  have hstate₁ : e₁.state = inj (decide (0 < (d.store ctr).length)) := by
    cases hl : d.store ctr <;> simp [e₁, popped, hl]
  have hdbl₁ : e₁.store dbl = List.replicate a u := by
    simp [e₁, popped, Function.update_of_ne (Ne.symm hcd), hdbl]
  have htmp₁ : e₁.store tmp = [] := by
    simp [e₁, popped, Function.update_of_ne (Ne.symm hct), htmp]
  obtain ⟨e, n, he, hn, hse, hie, hctre, hdble, htmpe, hke⟩ := doubling_loop (u := u) hprj
    ctr dbl tmp hcd hct hdt w bound (d.store ctr).length a e₁ he₁.good.2 hstate₁
    (by simp [e₁, popped]) hdbl₁ htmp₁ hb
  refine ⟨e, (ExecT.seq he₁ he).weaken (by omega), hse, by rw [hie]; rfl, hctre, hdble,
    htmpe, ?_⟩
  intro k hkc hkd hkt
  rw [hke k hkc hkd hkt]
  simp [e₁, popped, Function.update_of_ne hkc]

end

end Lax238815Proofs.TimeBridge
