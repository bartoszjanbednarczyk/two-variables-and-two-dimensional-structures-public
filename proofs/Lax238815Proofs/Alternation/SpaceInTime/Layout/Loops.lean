import Lax238815Proofs.Alternation.SpaceInTime.Layout.Nodes

/-!
# The loops of the layout routine

One run of the doubling loop on a region without marks of this loop appends as many cells as
the region has. One run of the loop of level `j + 1` runs the loop of level `j` once for every
input cell of the region. The outermost loop is repeated. In every case the cells of the
region are unchanged at the end and the appended cells carry no marks. For one full run of a
loop (`LevelSpec`) and for the repetitions (`reps_detReach`), the cost `t` of the round trips
satisfies `t + 5 (j + 1) ℓ² ≤ 5 (j + 1) ℓ'²`, where `ℓ` and `ℓ'` are the lengths of the region
before and after; these bounds telescope along consecutive runs.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {p : Params}

/-! ### Input cells and appended cells -/

/-- The number of cells of a region whose input track is not empty. -/
def inputCells (x : List (Cell p)) : ℕ := x.countP fun c => c.inp.isSome

/-- A region has at most as many input cells as cells. -/
theorem inputCells_le_length (x : List (Cell p)) : inputCells x ≤ x.length :=
  List.countP_le_length

/-- The head sweep of a loop keeps the number of input cells. -/
@[simp] theorem inputCells_markFirst (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    inputCells (markFirst j x) = inputCells x :=
  countP_inp_markFirst j x

/-- Appending cells beyond the input keeps the number of input cells. -/
@[simp] theorem inputCells_append_pad (x : List (Cell p)) (m : ℕ) :
    inputCells (x ++ List.replicate m (Cell.pad p)) = inputCells x := by
  simp [inputCells, List.countP_replicate]

/-- Appending cells beyond the input keeps the number of cells that are eligible for a loop
other than the doubling loop. -/
theorem countP_eligible_append_pad (j : Fin (p.deg + 1)) (hj : j.val ≠ 0) (x : List (Cell p))
    (m : ℕ) :
    (x ++ List.replicate m (Cell.pad p)).countP (eligible j) = x.countP (eligible j) := by
  simp [List.countP_replicate, eligible_pad j hj]

/-- Clearing marks in a region followed by cells beyond the input clears them in the region. -/
theorem map_clear_append_pad (j : Fin (p.deg + 1)) (x : List (Cell p)) (m : ℕ) :
    (x ++ List.replicate m (Cell.pad p)).map (setMark · j false) =
      x.map (setMark · j false) ++ List.replicate m (Cell.pad p) := by
  simp

/-- Appending cells beyond the input twice is appending them at once. -/
theorem append_pad_append_pad (x : List (Cell p)) (a b : ℕ) :
    x ++ List.replicate a (Cell.pad p) ++ List.replicate b (Cell.pad p) =
      x ++ List.replicate (a + b) (Cell.pad p) := by
  rw [List.append_assoc, List.replicate_append_replicate]

/-! ### The doubling loop -/

/-- One run of the doubling loop on a region with `m` cells without the mark of the loop
appends `m` cells and clears the marks of the loop; the cost is given exactly. -/
theorem doubling_detReach (r : Fin p.reps) (j : Fin (p.deg + 1)) (hj : j.val = 0) (m : ℕ) :
    ∀ x : List (Cell p), x.countP (eligible j) = m →
      ∃ t, t = (m + 2) * (2 * x.length + 5) + m ^ 2 + 3 * m ∧
        (prog p).DetReach t (Node.loopHead r j) x (clearTarget r j)
          (x.map (setMark · j false) ++ List.replicate m (Cell.pad p)) := by
  induction m with
  | zero =>
    intro x hx
    have h : (prog p).DetReach (2 * x.length + 5 + (2 * x.length + 5)) (Node.loopHead r j) x
        (clearTarget r j) (x.map (setMark · j false) ++ List.replicate 0 (Cell.pad p)) := by
      rw [List.replicate_zero, List.append_nil]
      exact .head (loopHead_detStep_none r j x hx) (loopClear_detStep r j x).detReach
    exact ⟨_, by ring, h⟩
  | succ m ih =>
    intro x hx
    have hstep := loopHead_detStep_double r j hj x (by omega)
    have hx' : (markFirst j x ++ [Cell.padMarked p]).countP (eligible j) = m := by
      simp [countP_eligible_markFirst, eligible_padMarked j hj, hx]
    obtain ⟨t, ht, hreach⟩ := ih _ hx'
    have hmap : (markFirst j x ++ [Cell.padMarked p]).map (setMark · j false) ++
        List.replicate m (Cell.pad p) =
        x.map (setMark · j false) ++ List.replicate (m + 1) (Cell.pad p) := by
      simp [map_clear_markFirst, setMark_padMarked j hj, List.replicate_succ]
    rw [hmap] at hreach
    refine ⟨_, ?_, .head hstep hreach⟩
    subst ht
    simp only [List.length_append, length_markFirst, List.length_singleton]
    ring

/-! ### The loops above the doubling loop -/

/-- The statement about one run of the loop of level `j` in the repetition `r`: on a region `x`
of at least two cells, without marks up to level `j` and with at least one input cell, the run
ends at `clearTarget` with `x` followed by cells beyond the input; the region is then
`2 ^ (ν ^ j)` times as long, where `ν` is the number of input cells; and the cost `t`
satisfies `t + 5 (j + 1) ℓ² ≤ 5 (j + 1) ℓ'²` for the lengths `ℓ` before and `ℓ'` after. -/
def LevelSpec (r : Fin p.reps) (j : ℕ) (hj : j < p.deg + 1) : Prop :=
  ∀ x : List (Cell p), CleanTo (j + 1) x → 2 ≤ x.length → 1 ≤ inputCells x →
    ∃ t, t + 5 * (j + 1) * x.length ^ 2 ≤
        5 * (j + 1) * (x.length * 2 ^ (inputCells x ^ j)) ^ 2 ∧
      (prog p).DetReach t (Node.loopHead r ⟨j, hj⟩) x (clearTarget r ⟨j, hj⟩)
        (x ++ List.replicate (x.length * 2 ^ (inputCells x ^ j) - x.length) (Cell.pad p))

/-- For `a ≤ b ≤ c`, the differences `b - a` and `c - b` add up to `c - a`. -/
theorem sub_add_sub_of_le {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : b - a + (c - b) = c - a := by
  omega

/-- The loop of level `j + 1` from a region with `m` eligible cells, given the statement about
the loop of level `j`: it runs the loop of level `j` once for every eligible cell, so the
region becomes `2 ^ (ν ^ j * m)` times as long, and it clears the marks of level `j + 1`. -/
theorem inner_detReach (r : Fin p.reps) (j : ℕ) (hj : j + 1 < p.deg + 1)
    (IH : LevelSpec r j (by omega)) (m : ℕ) :
    ∀ x : List (Cell p), CleanTo (j + 1) x → 2 ≤ x.length → 1 ≤ inputCells x →
      x.countP (eligible ⟨j + 1, hj⟩) = m →
      ∃ t, t + 5 * (j + 1) * x.length ^ 2 + 2 * x.length ≤
          5 * (j + 1) * (x.length * 2 ^ (inputCells x ^ j * m)) ^ 2 +
            6 * (x.length * 2 ^ (inputCells x ^ j * m)) + 5 * m + 10 ∧
        (prog p).DetReach t (Node.loopHead r ⟨j + 1, hj⟩) x (clearTarget r ⟨j + 1, hj⟩)
          (x.map (setMark · ⟨j + 1, hj⟩ false) ++
            List.replicate (x.length * 2 ^ (inputCells x ^ j * m) - x.length) (Cell.pad p)) := by
  induction m with
  | zero =>
    intro x _ _ _ hm
    have h : (prog p).DetReach (2 * x.length + 5 + (2 * x.length + 5))
        (Node.loopHead r ⟨j + 1, hj⟩) x (clearTarget r ⟨j + 1, hj⟩)
        (x.map (setMark · ⟨j + 1, hj⟩ false) ++
          List.replicate (x.length * 2 ^ (inputCells x ^ j * 0) - x.length) (Cell.pad p)) := by
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.sub_self, List.replicate_zero,
        List.append_nil]
      exact .head (loopHead_detStep_none r _ x hm) (loopClear_detStep r _ x).detReach
    refine ⟨_, ?_, h⟩
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
    omega
  | succ m ih =>
    intro x hx hlen hν hm
    -- the head marks one cell and enters the loop below
    have hstep := loopHead_detStep_enter r j hj x (by omega)
    obtain ⟨t₁, ht₁, h₁⟩ := IH (markFirst ⟨j + 1, hj⟩ x)
      (hx.markFirst ⟨j + 1, hj⟩ le_rfl) (by simpa using hlen) (by simpa using hν)
    rw [length_markFirst, inputCells_markFirst, clearTarget_of_lt r j hj] at h₁
    rw [length_markFirst, inputCells_markFirst] at ht₁
    -- the lengths before and after the run of the loop below
    have hD : 2 ≤ 2 ^ (inputCells x ^ j) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (inputCells x ^ j) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ hν)
    have hE : 1 ≤ 2 ^ (inputCells x ^ j * m) := Nat.one_le_two_pow
    have hDE : 2 ^ (inputCells x ^ j * (m + 1)) =
        2 ^ (inputCells x ^ j) * 2 ^ (inputCells x ^ j * m) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hDE]
    generalize 2 ^ (inputCells x ^ j) = D at hD h₁ ht₁
    have hle : x.length ≤ x.length * D := Nat.le_mul_of_pos_right _ (by omega)
    -- the remaining iterations, on the enlarged region
    obtain ⟨t₂, ht₂, h₂⟩ := ih
      (markFirst ⟨j + 1, hj⟩ x ++ List.replicate (x.length * D - x.length) (Cell.pad p))
      ((hx.markFirst ⟨j + 1, hj⟩ le_rfl).append_pad _)
      (by simp only [List.length_append, length_markFirst, List.length_replicate]; omega)
      (by simpa using hν)
      (by
        rw [countP_eligible_append_pad _ (by simp), countP_eligible_markFirst, hm]
        rfl)
    have hlen' : (markFirst ⟨j + 1, hj⟩ x ++
        List.replicate (x.length * D - x.length) (Cell.pad p)).length = x.length * D := by
      simp only [List.length_append, length_markFirst, List.length_replicate]
      omega
    rw [hlen', inputCells_append_pad, inputCells_markFirst, map_clear_append_pad,
      map_clear_markFirst, append_pad_append_pad] at h₂
    rw [hlen', inputCells_append_pad, inputCells_markFirst] at ht₂
    generalize 2 ^ (inputCells x ^ j * m) = E at hE h₂ ht₂
    have hle' : x.length * D ≤ x.length * D * E := Nat.le_mul_of_pos_right _ (by omega)
    rw [sub_add_sub_of_le hle hle'] at h₂
    rw [← Nat.mul_assoc]
    refine ⟨_, ?_, .head hstep (h₁.trans h₂)⟩
    have h4 : x.length * 2 ≤ x.length * D := Nat.mul_le_mul_left _ hD
    omega

/-- The statement about one run of a loop holds for every level: the doubling loop doubles the
region, and the loop of level `j + 1` runs the loop of level `j` once for every input cell. -/
theorem levelSpec (r : Fin p.reps) : ∀ (j : ℕ) (hj : j < p.deg + 1), LevelSpec r j hj
  | 0, hj => by
    intro x hx hlen _
    have hx' : CleanTo ((⟨0, hj⟩ : Fin (p.deg + 1)).val + 1) x := hx
    obtain ⟨t, ht, h⟩ := doubling_detReach r ⟨0, hj⟩ rfl x.length x (hx'.countP_eligible_zero rfl)
    rw [hx'.map_clear] at h
    have e : x.length * 2 ^ (inputCells x ^ 0) - x.length = x.length := by
      rw [pow_zero, pow_one]
      omega
    rw [e]
    refine ⟨t, ?_, h⟩
    subst ht
    rw [pow_zero, pow_one]
    nlinarith [Nat.mul_le_mul_right x.length hlen]
  | j + 1, hj => by
    intro x hx hlen hν
    have hx' : CleanTo ((⟨j + 1, hj⟩ : Fin (p.deg + 1)).val + 1) x := hx
    obtain ⟨t, ht, h⟩ := inner_detReach r j hj (levelSpec r j (by omega)) (inputCells x) x
      (hx.mono (by omega)) hlen hν (hx'.countP_eligible_pos (by simp))
    rw [hx'.map_clear, ← pow_succ] at h
    rw [← pow_succ] at ht
    refine ⟨t, ?_, h⟩
    have hD : 2 ≤ 2 ^ (inputCells x ^ (j + 1)) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (inputCells x ^ (j + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ hν)
    have hν' := inputCells_le_length x
    generalize 2 ^ (inputCells x ^ (j + 1)) = D at hD ht
    have h2 : 2 * x.length ≤ x.length * D := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hD
    generalize x.length * D = ℓ' at h2 ht
    generalize x.length = ℓ at hlen hν' h2 ht
    generalize inputCells x = ν at hν' ht
    have hkey : 6 * ℓ' + 5 * ℓ + 10 + 5 * ℓ ^ 2 ≤ 5 * ℓ' ^ 2 + 2 * ℓ := by
      nlinarith [Nat.mul_le_mul h2 h2, Nat.mul_le_mul_right ℓ' h2, Nat.mul_le_mul_right ℓ hlen]
    have e₁ : 5 * (j + 1 + 1) * ℓ ^ 2 = 5 * (j + 1) * ℓ ^ 2 + 5 * ℓ ^ 2 := by ring
    have e₂ : 5 * (j + 1 + 1) * ℓ' ^ 2 = 5 * (j + 1) * ℓ' ^ 2 + 5 * ℓ' ^ 2 := by ring
    omega

/-! ### The repetitions of the outermost loop -/

/-- From the head of the outermost loop with `k + 1` repetitions left, on a region `x` of at
least two cells without marks and with at least one input cell, the layout routine reaches the
initialisation with `x` followed by cells beyond the input; the region is then
`2 ^ ((k + 1) * ν ^ p.deg)` times as long, where `ν` is the number of input cells; and the cost
`t` satisfies `t + 5 (p.deg + 1) ℓ² ≤ 5 (p.deg + 1) ℓ'²` for the lengths `ℓ` before and `ℓ'`
after. -/
theorem reps_detReach (k : ℕ) :
    ∀ r : Fin p.reps, r.val + k + 1 = p.reps →
      ∀ x : List (Cell p), CleanTo (p.deg + 1) x → 2 ≤ x.length → 1 ≤ inputCells x →
        ∃ t, t + 5 * (p.deg + 1) * x.length ^ 2 ≤
            5 * (p.deg + 1) * (x.length * 2 ^ ((k + 1) * inputCells x ^ p.deg)) ^ 2 ∧
          (prog p).DetReach t (Node.loopHead r (Fin.last p.deg)) x Node.initA
            (x ++ List.replicate
              (x.length * 2 ^ ((k + 1) * inputCells x ^ p.deg) - x.length) (Cell.pad p)) := by
  induction k with
  | zero =>
    intro r hr x hx hlen hν
    obtain ⟨t, ht, h⟩ := levelSpec r p.deg (Nat.lt_succ_self _) x hx hlen hν
    have ht' : clearTarget r ⟨p.deg, Nat.lt_succ_self _⟩ = Node.initA :=
      clearTarget_last_of_not r (by omega)
    rw [ht'] at h
    rw [Nat.zero_add, Nat.one_mul]
    exact ⟨t, ht, h⟩
  | succ k ih =>
    intro r hr x hx hlen hν
    have hr' : r.val + 1 < p.reps := by omega
    obtain ⟨t₁, ht₁, h₁⟩ := levelSpec r p.deg (Nat.lt_succ_self _) x hx hlen hν
    have ht' : clearTarget r ⟨p.deg, Nat.lt_succ_self _⟩ =
        Node.loopHead ⟨r.val + 1, hr'⟩ (Fin.last p.deg) := clearTarget_last_of_lt r hr'
    rw [ht'] at h₁
    have hDE : 2 ^ ((k + 1 + 1) * inputCells x ^ p.deg) =
        2 ^ (inputCells x ^ p.deg) * 2 ^ ((k + 1) * inputCells x ^ p.deg) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hDE]
    have hD : 1 ≤ 2 ^ (inputCells x ^ p.deg) := Nat.one_le_two_pow
    generalize 2 ^ (inputCells x ^ p.deg) = D at hD h₁ ht₁
    have hle : x.length ≤ x.length * D := Nat.le_mul_of_pos_right _ (by omega)
    have hlen' : (x ++ List.replicate (x.length * D - x.length) (Cell.pad p)).length =
        x.length * D := by
      simp only [List.length_append, List.length_replicate]
      omega
    obtain ⟨t₂, ht₂, h₂⟩ := ih ⟨r.val + 1, hr'⟩ (by simp only; omega)
      (x ++ List.replicate (x.length * D - x.length) (Cell.pad p)) (hx.append_pad _)
      (by rw [hlen']; omega) (by simpa using hν)
    rw [hlen', inputCells_append_pad, append_pad_append_pad] at h₂
    rw [hlen', inputCells_append_pad] at ht₂
    have hE : 1 ≤ 2 ^ ((k + 1) * inputCells x ^ p.deg) := Nat.one_le_two_pow
    generalize 2 ^ ((k + 1) * inputCells x ^ p.deg) = E at hE h₂ ht₂
    have hle' : x.length * D ≤ x.length * D * E := Nat.le_mul_of_pos_right _ (by omega)
    rw [sub_add_sub_of_le hle hle'] at h₂
    rw [← Nat.mul_assoc]
    refine ⟨_, ?_, h₁.trans h₂⟩
    omega

/-! ### The framed input -/

/-- The framed input carries no marks. -/
theorem cleanTo_frame (k : ℕ) (w : Word) : CleanTo k (frame p w) := by
  intro c hc i _
  simp only [frame, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ⟨v, -, rfl⟩ | rfl <;> rfl

/-- Every cell of the framed input is an input cell. -/
theorem inputCells_frame (w : Word) : inputCells (frame p w) = w.length + 2 := by
  rw [inputCells, List.countP_eq_length.mpr, length_frame]
  intro c hc
  simp only [frame, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ⟨v, -, rfl⟩ | rfl <;> rfl

end Lax238815Proofs.Alternation.SpaceInTime
