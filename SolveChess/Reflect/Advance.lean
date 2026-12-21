import SolveChess.Reflect.Responses

/-! # One player for a collection of mating attacks

Extend a checked score to the preceding ply. On the winning side's turn
one suitable move suffices. On the other side's turn there must be a
legal move and every legal move must meet the deadline. The previous
score remains available at every position.
-/

namespace SolveChess.Reflect.Split.Develop.Finish.Ranked

open Bounds Frozen Horizon OpeningCertificate

variable {r : Lower} {c : Color} {p : Position} {k : Nat}

private def children (r : Lower) (p : Position) : List Nat :=
  (fastLegalMoves p).map fun m => r (applyMove p m)

private def next (c : Color) (r : Lower) (p : Position) : Nat :=
  let xs := children r p
  (if p.sideToMove = c then xs.max? else xs.min?).getD 0

/-- A new move spends one ply. No move can earn the score of checkmate. -/
def advance (c : Color) (r : Lower) : Lower := fun p =>
  max (r p) (min 99 (next c r p - 1))

private theorem child {v : Nat} :
    v ∈ children r p ↔ ∃ m, IsLegalMove p m ∧ r (applyMove p m) = v := by
  simp only [children, List.mem_map, mem_fastLegalMoves_iff]

private theorem threshold (pos : 0 < k) :
    k ≤ next c r p ↔ HasLegalMove p ∧
      (if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ k ≤ r (applyMove p m)
       else ∀ m, IsLegalMove p m → k ≤ r (applyMove p m)) := by
  have mem {m : Move} (h : IsLegalMove p m) : r (applyMove p m) ∈ children r p :=
    child.mpr ⟨m, h, rfl⟩
  unfold next
  dsimp only
  split <;> rename_i turn
  · cases h : (children r p).max? with
    | none =>
      have no : ¬HasLegalMove p := by
        rintro ⟨m, leg⟩
        have u := mem leg
        simp [List.max?_eq_none_iff.mp h] at u
      simp [no, Nat.not_le_of_lt pos]
    | some v =>
      obtain ⟨hit, high⟩ := List.max?_eq_some_iff.mp h
      obtain ⟨m, leg, eq⟩ := child.mp hit
      exact ⟨fun le => ⟨⟨m, leg⟩, m, leg, eq.symm ▸ le⟩,
        fun ⟨_, _, l, le⟩ => Nat.le_trans le (high _ (mem l))⟩
  cases h : (children r p).min? with
  | none =>
    have no : ¬HasLegalMove p := by
      rintro ⟨m, leg⟩
      have u := mem leg
      simp [List.min?_eq_none_iff.mp h] at u
    simp [no, Nat.not_le_of_lt pos]
  | some v =>
    obtain ⟨hit, low⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨m, leg, eq⟩ := child.mp hit
    change k ≤ v ↔ _
    exact ⟨fun le => ⟨⟨m, leg⟩, fun _ l => Nat.le_trans le (low _ (mem l))⟩,
      fun ⟨_, all⟩ => eq ▸ all m leg⟩

theorem advance_iff (positive : 0 < k) :
    k ≤ advance c r p ↔ k ≤ r p ∨ k < 100 ∧ HasLegalMove p ∧
      (if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ k < r (applyMove p m)
       else ∀ m, IsLegalMove p m → k < r (applyMove p m)) := by
  have h := threshold (c := c) (r := r) (p := p) (Nat.zero_lt_succ k)
  simp only [Nat.succ_le_iff] at h
  rw [← h]
  unfold advance
  omega

theorem advance_respects (resp : Respects r) : Respects (advance c r) := by
  intro p q eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have iff (n : Nat) : n ≤ advance c r p ↔ n ≤ advance c r q := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [advance_iff (Nat.zero_lt_succ n), resp _ _ eq, HasLegalMove, side,
        isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]
  exact Nat.le_antisymm ((iff _).mp (Nat.le_refl _)) ((iff _).mpr (Nat.le_refl _))

theorem advance_valid (ok : Valid c r) : Valid c (advance c r) := by
  intro p pos
  have base (q : Position) : r q ≤ advance c r q := Nat.le_max_left _ _
  have step : Progress c r p (advance c r p) := by
    rcases (advance_iff pos).mp (Nat.le_refl _) with old | moves
    · rw [Nat.le_antisymm old (base p)] at pos ⊢
      exact ok _ pos
    exact .inr moves
  rcases step with mat | ⟨small, has, moves⟩
  · exact .inl mat
  refine .inr ⟨small, has, ?_⟩
  split at moves <;> rename_i turn
  · rw [if_pos turn]
    obtain ⟨m, leg, le⟩ := moves
    exact ⟨m, leg, Nat.lt_of_lt_of_le le (base _)⟩
  rw [if_neg turn]
  exact fun m leg => Nat.lt_of_lt_of_le (moves m leg) (base _)

/-- A reset on the first move can hide a high clock at the earlier
    position. Check the actual clocks before this move in both histories. -/
def timely (x : Case) : Bool :=
  decide ((endOf x.direct.dropLast).halfMoveClock + (2*x.depth+1) < 100) &&
  decide ((endOf x.split.dropLast).halfMoveClock + (2*x.depth+1) < 100)

def starts (c : Color) (r : Lower) (ms : List Move) (n : Nat) : Prop :=
  ReachableState (endOf ms.dropLast) ∧
    ForcesBy c (play c (advance c r)) (endOf ms.dropLast) (n+1)

/-- Keep the score and the existence of a move at the earlier position.
    These facts survive a change in the clock or repetition history. -/
def scored (c : Color) (r : Lower) (ms : List Move) (n : Nat) : Prop :=
  starts c r ms n ∧ 0 < advance c r (endOf ms.dropLast).position ∧
    HasLegalMove (endOf ms.dropLast).position

private theorem prior {ms : List Move} {n : Nat}
    (valid : Valid c r) (resp : Respects r)
    (ne : ms ≠ []) (path : LegalLine initialState ms)
    (turn : (endOf ms).position.sideToMove = c.opponent)
    (one : once (endOf ms) = true)
    (le : 100 - n ≤ r (endOf ms).position)
    (time : (endOf ms.dropLast).halfMoveClock + (n+1) < 100) :
    scored c r ms n := by
  suffices ∀ (ds : List Move) (m : Move), ms = ds ++ [m] → scored c r ms n from
    this ms.dropLast (ms.getLast ne) (List.dropLast_concat_getLast ne).symm
  intro ds m eq
  subst ms
  obtain ⟨before, legal⟩ := Guard.lastLegal path
  have after : endOf (ds ++ [m]) = stepState (endOf ds) m := by simp [endOf]
  rw [after] at le turn one
  have side : (endOf ds).position.sideToMove = c := by
    simpa [stepState, applyMove] using congrArg Color.opponent turn
  simp only [List.dropLast_concat] at time
  have few (key : PositionKey) : (endOf ds).history.count key < 2 :=
    Nat.lt_of_le_of_lt List.count_le_count_cons (count_lt one key)
  have step : 100 - (n+1) ≤ advance c r (endOf ds).position := by
    rw [advance_iff (by omega)]
    refine .inr ⟨by omega, ⟨m, legal.2⟩, ?_⟩
    rw [if_pos side]
    change 100 - n ≤ r (applyMove (endOf ds).position m) at le
    exact ⟨m, legal.2, by omega⟩
  simp only [scored, starts, List.dropLast_concat]
  refine ⟨⟨.replay .initial before, fromScore (advance_respects resp) (advance_valid valid)
    (by omega) (by omega) (Nat.lt_trans (few _) (by decide)) (fun _ _ => few _)⟩, by omega, m, legal.2⟩

private theorem line {ms : List Move} {n : Nat} {f : Strategy c}
    (path : prefixOK initialState ms = true) (one : once (endOf ms) = true)
    (win : ForcesBy c f (endOf ms) n) : LegalLine initialState ms := by
  have live : Frozen.test (endOf ms) c = true := Frozen.test_iff.mpr ⟨_, win.1⟩
  rw [once_test one] at live
  exact legal_to_live path one (Frozen.not_dead live)

/-- The same two players work from every listed start. They also choose
    the first move by score, so the caller need not select a tree. -/
theorem before_scored {ps : List Case} (tested : ps.all Case.check = true)
    (clocks : ps.all timely = true) (x : Case) (mem : x ∈ ps) :
    scored .black (table ps) x.direct (2*x.depth) ∧
    scored .white (table ps ∘ pos) x.split (2*x.depth) := by
  have ok := List.all_eq_true.mp tested x mem
  have time := List.all_eq_true.mp clocks x mem
  have wins := both tested mem
  simp only [Case.check, Case.paths, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    sameKey_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, sa⟩, sb⟩, _⟩, _⟩, eq⟩, turn⟩, _⟩ := ok
  simp only [timely, Bool.and_eq_true, decide_eq_true_eq] at time
  have side : (endOf x.split).position.sideToMove = .black := by
    have flip : (endOf x.split).position.sideToMove.opponent = .white :=
      (congrArg PositionKey.sideToMove eq).trans turn
    simpa using congrArg Color.opponent flip
  have resp : Respects (table ps) := same _
  have root : (x.position, 100 - 2*x.depth) ∈ rows x.depth x.position x.tree ∨
      (x.position, 100) ∈ rows x.depth x.position x.tree := by
    cases x.depth <;> cases x.tree <;> simp [rows]
  have enough : 100 - 2*x.depth ≤ table ps x.position := by
    have give (v : Nat) (hit : (x.position, v) ∈ rows x.depth x.position x.tree) :
        v ≤ table ps x.position :=
      stored (xs := entries ps) (List.mem_flatMap.mpr ⟨x, mem, hit⟩)
    rcases root with h | h
    · exact give _ h
    exact Nat.le_trans (Nat.sub_le _ _) (give _ h)
  exact ⟨prior (valid tested) resp (by simp [Case.direct, directLine, Split.before])
      (line (Queen.fast_prefix a) sa wins.1.2) turn sa enough time.1,
    prior (reflect (valid tested)) (Reflect.respects resp) (by simp [Case.split, splitLine, after])
      (line (Queen.fast_prefix b) sb wins.2.2) side sb
      (Nat.le_trans enough (Nat.le_of_eq (resp _ _ eq.symm))) time.2⟩

/-- The same two players work from every listed start. They also choose
    the first move by score, so the caller need not select a tree. -/
theorem before {ps : List Case} (tested : ps.all Case.check = true)
    (clocks : ps.all timely = true) (x : Case) (mem : x ∈ ps) :
    starts .black (table ps) x.direct (2*x.depth) ∧
    starts .white (table ps ∘ pos) x.split (2*x.depth) := by
  have ok := before_scored tested clocks x mem
  exact ⟨ok.1.1, ok.2.1⟩

end SolveChess.Reflect.Split.Develop.Finish.Ranked
