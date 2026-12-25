import Lax238815Proofs.Alternation.SpaceInTime.Encoding

/-!
# Correctness of the terminal check

The terminal check of `Checks` accepts a configuration track over the input track of an input
`w` exactly when the track is the encoding of a terminal configuration of `N` on `w` whose
control state is accepting.

The file has three parts. The first describes the encodings of configurations position by
position (`getElem_enc`, `eq_enc_iff`) and shows that a track of `L` cells on which the mark of
the input head is on exactly one position, below `n + 2` for inputs of length `n`, and exactly
one cell carries a control state is an encoding (`exists_enc_of_marks`); it also says when a
configuration is terminal (`terminal_expand_iff`).
The second part analyses an automaton that looks for a mark that must occur exactly once; the
terminal check is the product of two such automata, one for the mark of the input head and one
for the control state. The third part puts the two together.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations

variable {N : Machine}

/-! ### Encodings of configurations, position by position -/

/-- Two track symbols are equal exactly when they have the same work symbol, the same control
state and the same mark of the input head. -/
theorem sym_eq_iff (s t : Sym N) :
    s = t ↔ s.work = t.work ∧ s.head = t.head ∧ s.inHead = t.inHead := by
  cases s
  cases t
  simp

/-- The cell `j` of the encoding of a configuration holds the work symbol of the work cell `j`,
the control state exactly if the work head is at `j`, and the mark of the input head exactly if
the input head is at `j`. -/
theorem getElem_enc {n L : ℕ} (α : Config N n L) (j : ℕ) (hj : j < (enc α).length) :
    (enc α)[j] =
      ⟨α.tape ⟨j, hj.trans_eq (length_enc α)⟩,
        if j = α.workHead.val then some α.state else none,
        decide (j = α.inputHead.val)⟩ := by
  simp [enc, Fin.ext_iff]

/-- The cell `j` of the input track holds the symbol at the position `j` of the input tape if
`j ≤ |w| + 1`, and nothing otherwise. -/
theorem getElem_inputTrack (w : Word) (L j : ℕ) (hj : j < (inputTrack w L).length) :
    (inputTrack w L)[j] = if j < w.length + 2 then some (readInput w j) else none := by
  simp [inputTrack]

/-- A track of `L` cells is the encoding of the configuration `α` exactly when every cell `j`
holds the work symbol of the work cell `j` of `α`, the control state of `α` exactly if the work
head of `α` is at `j`, and the mark of the input head exactly if the input head of `α` is at
`j`. -/
theorem eq_enc_iff {n L : ℕ} (B : List (Sym N)) (hB : B.length = L) (α : Config N n L) :
    B = enc α ↔ ∀ (j : ℕ) (hj : j < B.length),
      B[j].work = α.tape ⟨j, hj.trans_eq hB⟩ ∧
      B[j].head = (if j = α.workHead.val then some α.state else none) ∧
      B[j].inHead = decide (j = α.inputHead.val) := by
  constructor
  · rintro rfl j hj
    rw [getElem_enc]
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    refine List.ext_getElem (by simp [hB]) fun j h1 h2 => ?_
    rw [getElem_enc, sym_eq_iff]
    exact h j h1

/-- A track of `L` cells whose only mark of the input head is at the position `P < n + 2` and
whose only cell with a control state is the cell `h < L`, with the state `q`, is the encoding of
a configuration: the one with the state `q`, the input head at `P`, the work head at `h` and the
work symbols of the track. Positions `P ≥ L` are allowed: then the track has no mark of the
input head. -/
theorem exists_enc_of_marks {n L : ℕ} (B : List (Sym N)) (hB : B.length = L) (P h : ℕ)
    (hP : P < n + 2) (hh : h < L) (q : N.Q)
    (hin : ∀ (j : ℕ) (hj : j < B.length), B[j].inHead = decide (j = P))
    (hhd : ∀ (j : ℕ) (hj : j < B.length), B[j].head = if j = h then some q else none) :
    ∃ β : Config N n L, B = enc β ∧ β.state = q ∧ β.inputHead.val = P ∧ β.workHead.val = h ∧
      ∀ (j : ℕ) (hj : j < B.length), β.tape ⟨j, hj.trans_eq hB⟩ = B[j].work := by
  refine ⟨⟨q, ⟨P, hP⟩, ⟨h, hh⟩, fun j => (B[j.val]'(j.isLt.trans_eq hB.symm)).work⟩, ?_, rfl,
    rfl, rfl, fun j hj => rfl⟩
  rw [eq_enc_iff B hB]
  exact fun j hj => ⟨rfl, hhd j hj, hin j hj⟩

/-- A configuration with `L` work cells stands for a terminal configuration exactly when the
machine has no action for its control state, the input symbol under its input head and the work
symbol under its work head. -/
theorem terminal_expand_iff {n L : ℕ} (w : Word) (β : Config N n L) :
    N.Terminal w (expand β) ↔
      N.transition β.state (readInput w β.inputHead.val) (β.tape β.workHead) = ∅ := by
  have ht : (expand β).tape (expand β).workHead = β.tape β.workHead := by
    simp [expand]
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    refine h (N.execute w (expand β) a) ⟨a, ?_, rfl⟩
    rw [ht]
    exact ha
  · rintro h d ⟨a, ha, -⟩
    rw [ht] at ha
    change a ∈ N.transition β.state (readInput w β.inputHead.val) (β.tape β.workHead) at ha
    rw [h] at ha
    exact absurd ha (Finset.notMem_empty a)

/-! ### Looking for a mark that occurs exactly once -/

/-- One step of an automaton that looks for a mark that must occur exactly once and carry a
value. The function `m` tells what a letter shows: `none` if it has no mark, `some none` if it
has a mark without a value, and `some (some a)` if it has a mark with the value `a`. A mark
with a value on the first marked letter is remembered; a mark without a value, or a second
mark, makes the automaton fail. -/
def onceStep {τ α : Type} (m : τ → Option (Option α)) (s : Once α) (t : τ) : Once α :=
  match m t with
  | none => s
  | some v =>
    match s, v with
    | .none, some a => .one a
    | _, _ => .fail

/-- An automaton that has failed stays failed. -/
theorem foldl_onceStep_fail {τ α : Type} (m : τ → Option (Option α)) (l : List τ) :
    l.foldl (onceStep m) .fail = .fail := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.foldl_cons]
    have : onceStep m .fail t = .fail := by
      unfold onceStep
      cases m t <;> rfl
    rw [this, ih]

/-- An automaton that has seen the mark with the value `a` ends with a value exactly when no
further letter has a mark, and then the value is `a`. -/
theorem foldl_onceStep_one {τ α : Type} (m : τ → Option (Option α)) (a a' : α) (l : List τ) :
    l.foldl (onceStep m) (.one a) = .one a' ↔ a' = a ∧ ∀ t ∈ l, m t = none := by
  induction l with
  | nil =>
    simp only [List.foldl_nil, Once.one.injEq, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact eq_comm
  | cons t l ih =>
    rw [List.foldl_cons]
    cases hm : m t with
    | none =>
      have : onceStep m (.one a) t = .one a := by
        unfold onceStep
        rw [hm]
      rw [this, ih]
      simp [hm]
    | some v =>
      have : onceStep m (.one a) t = .fail := by
        unfold onceStep
        rw [hm]
      rw [this, foldl_onceStep_fail]
      simp [hm]

/-- An automaton that starts without having seen a mark ends with the value `a` exactly when
exactly one letter has a mark and this mark carries the value `a`. -/
theorem foldl_onceStep_none {τ α : Type} (m : τ → Option (Option α)) (a : α) (l : List τ) :
    l.foldl (onceStep m) .none = .one a ↔
      ∃ (P : ℕ) (hP : P < l.length), m l[P] = some (some a) ∧
        ∀ (j : ℕ) (hj : j < l.length), j ≠ P → m l[j] = none := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons]
    cases hm : m t with
    | none =>
      have : onceStep m .none t = .none := by
        unfold onceStep
        rw [hm]
      rw [this, ih]
      constructor
      · rintro ⟨P, hP, h1, h2⟩
        refine ⟨P + 1, by simpa using hP, by simpa using h1, fun j hj hne => ?_⟩
        rcases j with _ | j
        · simpa using hm
        · simpa using h2 j (by simpa using hj) (by omega)
      · rintro ⟨P, hP, h1, h2⟩
        rcases P with _ | P
        · simp [hm] at h1
        · refine ⟨P, by simpa using hP, by simpa using h1, fun j hj hne => ?_⟩
          exact h2 (j + 1) (by simpa using hj) (by omega)
    | some v =>
      cases v with
      | none =>
        have : onceStep m .none t = .fail := by
          unfold onceStep
          rw [hm]
        rw [this, foldl_onceStep_fail]
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro P hP h1
        rcases P with _ | P
        · simp [hm] at h1
        · intro h2
          have := h2 0 (by simp) (by omega)
          simp [hm] at this
      | some b =>
        have : onceStep m .none t = .one b := by
          unfold onceStep
          rw [hm]
        rw [this, foldl_onceStep_one]
        constructor
        · rintro ⟨rfl, h2⟩
          refine ⟨0, by simp, by simpa using hm, fun j hj hne => ?_⟩
          rcases j with _ | j
          · exact absurd rfl hne
          · simpa using h2 _ (List.getElem_mem (by simpa using hj))
        · rintro ⟨P, hP, h1, h2⟩
          rcases P with _ | P
          · refine ⟨by simpa [hm] using h1.symm, fun x hx => ?_⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            exact h2 (j + 1) (by simpa using hj) (by omega)
          · have := h2 0 (by simp) (by omega)
            simp [hm] at this

/-! ### The terminal check as two such automata -/

/-- What a cell shows to the automaton for the input head: nothing if the configuration track
has no mark of the input head there, and otherwise the content of the input track. -/
def inMark (t : Option InputSymbol × Sym N) : Option (Option InputSymbol) :=
  if t.2.inHead then some t.1 else none

/-- What a cell shows to the automaton for the work head: nothing if the configuration track
has no control state there, and otherwise the control state with the work symbol. -/
def stMark (t : Option InputSymbol × Sym N) : Option (Option (N.Q × N.Γ)) :=
  t.2.head.map fun q => some (q, t.2.work)

/-- One step of the terminal check is one step of the automaton for the input head and one step
of the automaton for the work head. -/
theorem termStep_eq (s : TermState N) (t : Option InputSymbol × Sym N) :
    termStep s t.1 t.2 = (onceStep inMark s.1 t, onceStep stMark s.2 t) := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨i, ⟨g, hd, ih⟩⟩ := t
  cases ih <;> cases hd <;> cases s1 <;> cases s2 <;> cases i <;> rfl

/-- The terminal check on a list of cells is the pair of the runs of the two automata. -/
theorem foldl_termStep_eq (s : TermState N) (l : List (Option InputSymbol × Sym N)) :
    l.foldl (fun s t => termStep s t.1 t.2) s =
      (l.foldl (onceStep inMark) s.1, l.foldl (onceStep stMark) s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih => rw [List.foldl_cons, ih, termStep_eq, List.foldl_cons, List.foldl_cons]

/-- The automaton for the input head of the terminal check ends with the input symbol `i`
exactly when the configuration track has its only mark of the input head at one position `P`
and the input track holds `i` there. -/
theorem termRun_fst_eq_one_iff (I : List (Option InputSymbol)) (B : List (Sym N))
    (hB : B.length = I.length) (i : InputSymbol) :
    (termRun I B : TermState N).1 = .one i ↔
      ∃ (P : ℕ) (hP : P < B.length), I[P]'(hP.trans_eq hB) = some i ∧
        ∀ (j : ℕ) (hj : j < B.length), B[j].inHead = decide (j = P) := by
  rw [termRun, foldl_termStep_eq]
  change (List.zip I B).foldl (onceStep inMark) .none = .one i ↔ _
  rw [foldl_onceStep_none]
  have hlen : (List.zip I B).length = B.length := by simp [hB]
  constructor
  · rintro ⟨P, hP, h1, h2⟩
    have hP' : P < B.length := hP.trans_eq hlen
    have hmark : B[P].inHead = true ∧ I[P]'(hP'.trans_eq hB) = some i := by
      simp only [inMark, List.getElem_zip] at h1
      by_cases hb : B[P].inHead = true
      · exact ⟨hb, by simpa [hb] using h1⟩
      · simp [hb] at h1
    refine ⟨P, hP', hmark.2, fun j hj => ?_⟩
    by_cases hjP : j = P
    · subst hjP
      simpa using hmark.1
    · have := h2 j (hj.trans_eq hlen.symm) hjP
      simp only [inMark, List.getElem_zip] at this
      by_cases hb : B[j].inHead = true
      · simp [hb] at this
      · simpa [hjP] using hb
  · rintro ⟨P, hP, h1, h2⟩
    refine ⟨P, hP.trans_eq hlen.symm, ?_, fun j hj hne => ?_⟩
    · simp [inMark, List.getElem_zip, h2 P hP, h1]
    · simp [inMark, List.getElem_zip, h2 j (hj.trans_eq hlen), hne]

/-- The automaton for the work head of the terminal check ends with the control state `q` and
the work symbol `g` exactly when the configuration track has its only control state, which is
`q`, on one cell `h` and the work symbol of this cell is `g`. -/
theorem termRun_snd_eq_one_iff (I : List (Option InputSymbol)) (B : List (Sym N))
    (hB : B.length = I.length) (q : N.Q) (g : N.Γ) :
    (termRun I B : TermState N).2 = .one (q, g) ↔
      ∃ (h : ℕ) (hh : h < B.length), B[h].work = g ∧
        ∀ (j : ℕ) (hj : j < B.length), B[j].head = if j = h then some q else none := by
  rw [termRun, foldl_termStep_eq]
  change (List.zip I B).foldl (onceStep stMark) .none = .one (q, g) ↔ _
  rw [foldl_onceStep_none]
  have hlen : (List.zip I B).length = B.length := by simp [hB]
  constructor
  · rintro ⟨h, hh, h1, h2⟩
    have hh' : h < B.length := hh.trans_eq hlen
    have hmark : B[h].head = some q ∧ B[h].work = g := by
      simp only [stMark, List.getElem_zip] at h1
      cases hb : B[h].head with
      | none => simp [hb] at h1
      | some q' => simpa [hb] using h1
    refine ⟨h, hh', hmark.2, fun j hj => ?_⟩
    by_cases hjh : j = h
    · subst hjh
      simpa using hmark.1
    · have := h2 j (hj.trans_eq hlen.symm) hjh
      simp only [stMark, List.getElem_zip] at this
      simpa [hjh] using this
  · rintro ⟨h, hh, h1, h2⟩
    refine ⟨h, hh.trans_eq hlen.symm, ?_, fun j hj hne => ?_⟩
    · simp [stMark, List.getElem_zip, h2 h hh, h1]
    · simp [stMark, List.getElem_zip, h2 j (hj.trans_eq hlen), hne]

/-- The terminal check accepts in a final state exactly when both automata have ended with a
value, the machine has no action for these values, and the control state is accepting. -/
theorem termAccept_iff (s : TermState N) :
    termAccept s = true ↔ ∃ (i : InputSymbol) (q : N.Q) (g : N.Γ),
      s.1 = .one i ∧ s.2 = .one (q, g) ∧ N.transition q i g = ∅ ∧ N.accept q = true := by
  obtain ⟨s1, s2⟩ := s
  cases s1 with
  | none => simp [termAccept]
  | fail => simp [termAccept]
  | one i =>
    cases s2 with
    | none => simp [termAccept]
    | fail => simp [termAccept]
    | one x =>
      obtain ⟨q, g⟩ := x
      simp [termAccept]

/-! ### Correctness of the terminal check -/

/-- The terminal check accepts exactly the encodings of the terminal configurations whose
control state is accepting. -/
theorem termOK_iff (w : Word) (L : ℕ) (hL : w.length + 2 ≤ L) (B : List (Sym N)) :
    termOK (inputTrack w L) B ↔
      ∃ β : Config N w.length L, B = enc β ∧ N.Terminal w (expand β) ∧
        N.accept β.state = true := by
  constructor
  · rintro ⟨hB, hacc⟩
    obtain ⟨i, q, g, h1, h2, htr, hq⟩ := (termAccept_iff _).mp hacc
    obtain ⟨P, hP, hi, hin⟩ := (termRun_fst_eq_one_iff _ B hB i).mp h1
    obtain ⟨h, hh, hg, hhd⟩ := (termRun_snd_eq_one_iff _ B hB q g).mp h2
    have hBL : B.length = L := hB.trans (length_inputTrack w L)
    rw [getElem_inputTrack] at hi
    have hPn : P < w.length + 2 := by
      by_contra hcon
      simp [hcon] at hi
    have hi' : readInput w P = i := by simpa [hPn] using hi
    obtain ⟨β, hβ, hst, hih, hwh, htape⟩ :=
      exists_enc_of_marks B hBL P h hPn (hh.trans_eq hBL) q hin hhd
    refine ⟨β, hβ, (terminal_expand_iff w β).mpr ?_, by rw [hst]; exact hq⟩
    have hcell : β.tape β.workHead = g := by
      rw [← hg, ← htape h hh]
      exact congrArg β.tape (Fin.ext hwh)
    rw [hst, hih, hi', hcell]
    exact htr
  · rintro ⟨β, rfl, hterm, hq⟩
    have hB : (enc β).length = (inputTrack w L).length := by simp
    have hP : β.inputHead.val < (enc β).length := by
      rw [length_enc]
      exact lt_of_lt_of_le β.inputHead.isLt hL
    have hh : β.workHead.val < (enc β).length := by
      rw [length_enc]
      exact β.workHead.isLt
    refine ⟨hB, (termAccept_iff _).mpr
      ⟨readInput w β.inputHead.val, β.state, β.tape β.workHead, ?_, ?_,
        (terminal_expand_iff w β).mp hterm, hq⟩⟩
    · refine (termRun_fst_eq_one_iff _ _ hB _).mpr ⟨β.inputHead.val, hP, ?_, fun j hj => ?_⟩
      · rw [getElem_inputTrack, if_pos β.inputHead.isLt]
      · rw [getElem_enc]
    · refine (termRun_snd_eq_one_iff _ _ hB _ _).mpr ⟨β.workHead.val, hh, ?_, fun j hj => ?_⟩
      · rw [getElem_enc]
      · rw [getElem_enc]

end Lax238815Proofs.Alternation.SpaceInTime
