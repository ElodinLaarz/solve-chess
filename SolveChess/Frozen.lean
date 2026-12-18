import SolveChess.Solution
import SolveChess.BareKings

/-! # Searching with a fixed repetition set

Freeze the keys that have already occurred at least twice when search begins.
A move onto such a key or up to halfmove 100 must mate to preserve a forced
win. The root is special because the player on move can decline a claim.

This is a reference algorithm. Its recursion is finite but does no caching.
The correctness proof and the translation to FIDE play are in FrozenPlay.
-/

namespace SolveChess.Frozen

abbrev Blocked := PositionKey → Bool

def freeze (s : GameState) : Blocked :=
  fun x => decide (2 ≤ s.history.count x)

def tick (p : Position) (k : Nat) (m : Move) : Nat :=
  if resetsHalfMoveClock p m then 0 else k + 1

def Mate (c : Color) (p : Position) : Prop :=
  IsCheckmate p ∧ p.sideToMove.opponent = c

instance (c : Color) (p : Position) : Decidable (Mate c p) := by
  unfold Mate
  infer_instance

/-- On an opponent turn a single failed test suffices to refute the win. -/
private def branch (c : Color) (p : Position) (moves : List Move)
    (legal : ∀ m ∈ moves, IsLegalMove p m) (test : ∀ m, IsLegalMove p m → Bool) : Bool :=
  let f := fun m : {m // m ∈ moves} => test m.val (legal _ m.property)
  if p.sideToMove = c then moves.attach.any f else moves.attach.all f

private theorem branch_spec (c : Color) (p : Position) (test : ∀ m, IsLegalMove p m → Bool) :
    branch c p (legalMoves p) (fun m => (mem_legalMoves_iff p m).mp) test = true ↔
      if p.sideToMove = c then ∃ m, ∃ hm : IsLegalMove p m, test m hm = true
      else ∀ m, ∀ hm : IsLegalMove p m, test m hm = true := by
  unfold branch
  dsimp only
  split
  · rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨m, h⟩, _, t⟩
      exact ⟨m, (mem_legalMoves_iff _ _).mp h, t⟩
    · rintro ⟨m, h, t⟩
      exact ⟨⟨m, (mem_legalMoves_iff _ _).mpr h⟩, List.mem_attach _ _, t⟩
  · rw [List.all_eq_true]
    constructor
    · exact fun h m hm => h ⟨m, (mem_legalMoves_iff _ _).mpr hm⟩ (List.mem_attach _ _)
    · exact fun h m _ => h m.val ((mem_legalMoves_iff _ _).mp m.property)

/-- The recursive search has no history argument and never updates b.
    Opposing claims are available at 100. Even the attacking side must
    respect the automatic draw at 150 unless the game has ended in mate. -/
def wins (b : Blocked) (c : Color) (p : Position) (k : Nat) : Bool :=
  let moves := legalMoves p
  if _h : k < 150 ∧ (p.sideToMove = c ∨ k < 100) ∧ moves ≠ [] ∧
      ¬ OnlyNonAdjacentKings p.board then
    branch c p moves (fun m => (mem_legalMoves_iff p m).mp) fun m _ =>
      let q := applyMove p m
      let j := tick p k m
      if j < 100 ∧ b (positionKey q) = false then wins b c q j
      else decide (Mate c q)
  else decide ((InCheck p.board p.sideToMove ∧ moves = []) ∧ p.sideToMove.opponent = c)
termination_by stateMeasure ⟨p, k, []⟩
decreasing_by
  exact stateMeasure_lt_of_legalMove (s := ⟨p, k, []⟩) _h.1 ‹IsLegalMove p m›

/-- Check root repetitions separately from the fixed set for destinations. -/
def test (s : GameState) (c : Color) : Bool :=
  if repetitionCount s < 5 ∧ (s.position.sideToMove = c ∨ repetitionCount s < 3)
  then wins (freeze s) c s.position s.halfMoveClock
  else decide (Mate c s.position)

def Good (b : Blocked) (c : Color) (p : Position) (k : Nat) (m : Move) : Prop :=
  let q := applyMove p m
  let j := tick p k m
  if j < 100 ∧ b (positionKey q) = false then wins b c q j = true
  else Mate c q

instance (b : Blocked) (c : Color) (p : Position) (k : Nat) (m : Move) :
    Decidable (Good b c p k m) := by
  unfold Good
  dsimp only
  split <;> infer_instance

theorem wins_spec {b : Blocked} {c : Color} {p : Position} {k : Nat} :
    wins b c p k = true ↔ Mate c p ∨
      k < 150 ∧ (p.sideToMove = c ∨ k < 100) ∧ HasLegalMove p ∧ ¬ OnlyNonAdjacentKings p.board ∧
      (if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ Good b c p k m
       else ∀ m, IsLegalMove p m → Good b c p k m) := by
  rw [wins]
  dsimp only
  split
  · rename_i h
    have moves := (hasLegalMove_iff_nonempty _).mpr h.2.2.1
    have no : ¬ Mate c p := fun mate => mate.1.2 moves
    have aux (a : Prop) [Decidable a] (u : Bool) (v : Prop) [Decidable v] :
        ((if a then u else decide v) = true) = (if a then u = true else v) := by
      split <;> simp
    simp only [branch_spec, no, false_or, h.1, h.2.1, moves, h.2.2.2,
      not_false_eq_true, true_and, Good, aux, exists_prop]
  · rename_i h
    rw [decide_eq_true_eq]
    rw [or_iff_left (fun x => h ⟨x.1, x.2.1, (hasLegalMove_iff_nonempty _).mp x.2.2.1,
      x.2.2.2.1⟩)]
    simp [Mate, IsCheckmate, hasLegalMove_iff_nonempty]

/-- En passant is a pawn move, so the raw target cannot affect the clock. -/
private theorem reset_eq (p : Position) (m : Move) :
    resetsHalfMoveClock p m = (isPawnMove p m || (p.board m.toSq).isSome) := by
  by_cases h : IsEnPassantMove p m
  · simp [resetsHalfMoveClock, isPawnMove, h.1]
  · simp [resetsHalfMoveClock, isCapture, h]

theorem wins_congr {b : Blocked} {c : Color} {p q : Position} {k : Nat}
    (eq : positionKey p = positionKey q) : wins b c p k = wins b c q k := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  apply Bool.eq_iff_iff.mpr
  rw [wins_spec, wins_spec]
  simp only [Good, Mate, IsCheckmate, HasLegalMove, tick, reset_eq, isPawnMove,
    side, board, isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]

/-- From 99 through 149, each move either resets the clock or reaches
    the claim threshold. In the latter case only immediate mate wins. -/
theorem wins_ge_99 {b : Blocked} {p : Position} {k : Nat} (lo : 99 ≤ k) (hi : k < 150) :
    wins b p.sideToMove p k = wins b p.sideToMove p 149 := by
  have same (m : Move) : Good b p.sideToMove p k m ↔ Good b p.sideToMove p 149 m := by
    by_cases reset : resetsHalfMoveClock p m = true
    · simp only [Good, tick, reset, if_true]
    · have late : ¬ k + 1 < 100 := by omega
      simp [Good, tick, reset, late]
  apply Bool.eq_iff_iff.mpr
  rw [wins_spec, wins_spec]
  simp only [hi, show 149 < 150 from by decide, if_true, true_or, same]

/-- Find the last winning clock at or below the limit. Zero also serves
    as a default on positions where there is no win. -/
private def scan (b : Blocked) (c : Color) (p : Position) : Nat → Nat
  | 0 => 0
  | n+1 => if wins b c p (n+1) then n+1 else scan b c p n

private theorem scan_spec {b : Blocked} {c : Color} {p : Position} {k n : Nat}
    (win : wins b c p k = true) (le : k ≤ n) :
    k ≤ scan b c p n ∧ wins b c p (scan b c p n) = true := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero le; exact ⟨le, win⟩
  | succ n ih =>
    rw [scan]
    split
    · exact ⟨le, ‹_›⟩
    · rename_i bad
      apply ih
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le (fun he => bad (by subst k; exact win)))

/-- For the moving side, one test covers the whole 99-149 interval. -/
def latest (b : Blocked) (c : Color) (p : Position) (n : Nat) : Nat :=
  if 99 ≤ n ∧ n < 150 ∧ p.sideToMove = c then
    if wins b c p n then n else scan b c p 98
  else scan b c p n

theorem latest_spec {b : Blocked} {c : Color} {p : Position} {k n : Nat}
    (win : wins b c p k = true) (le : k ≤ n) :
    k ≤ latest b c p n ∧ wins b c p (latest b c p n) = true := by
  unfold latest
  split
  · rename_i h
    split
    · exact ⟨le, ‹_›⟩
    · rename_i fail
      apply scan_spec win
      by_cases lo : 99 ≤ k
      · obtain ⟨low, high, rfl⟩ := h
        rw [wins_ge_99 lo (by omega), ← wins_ge_99 low high] at win
        contradiction
      · omega
  · exact scan_spec win le

private theorem scan_le (b : Blocked) (c : Color) (p : Position) (n : Nat) :
    scan b c p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [scan]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le ih

theorem latest_le (b : Blocked) (c : Color) (p : Position) (n : Nat) :
    latest b c p n ≤ n := by
  unfold latest
  split
  · rename_i h
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (scan_le _ _ _ _) (by omega)
  · exact scan_le _ _ _ _

theorem latest_range (b : Blocked) (p : Position) :
    latest b p.sideToMove p 149 ≤ 98 ∨ latest b p.sideToMove p 149 = 149 := by
  rw [latest, if_pos (by simp)]
  split
  · exact .inr rfl
  · exact .inl (scan_le _ _ _ _)

/-- The rank depends only on the key for a fixed search. -/
def rank (b : Blocked) (c : Color) (p : Position) :=
  stateMeasure ⟨p, latest b c p 149, []⟩

theorem latest_congr {b : Blocked} {c : Color} {p q : Position}
    (eq : positionKey p = positionKey q) (n : Nat) : latest b c p n = latest b c q n := by
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have same (j : Nat) : scan b c p j = scan b c q j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [scan, wins_congr eq, ih]
  simp only [latest, side, wins_congr eq, same]

theorem rank_congr {b : Blocked} {c : Color} {p q : Position}
    (eq : positionKey p = positionKey q) : rank b c p = rank b c q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  simp only [rank, stateMeasure, board, latest_congr eq]

theorem mate_wins {c : Color} {p : Position} (h : Mate c p) (b : Blocked) (k : Nat) :
    wins b c p k = true := wins_spec.mpr (.inl h)

theorem good_iff {b : Blocked} {c : Color} {p : Position} {k : Nat} {m : Move} :
    Good b c p k m ↔ Mate c (applyMove p m) ∨
      tick p k m < 100 ∧ b (positionKey (applyMove p m)) = false ∧
      wins b c (applyMove p m) (tick p k m) = true := by
  unfold Good
  dsimp only
  split
  · rename_i h
    exact ⟨fun w => .inr ⟨h.1, h.2, w⟩, fun w => w.elim (fun h => mate_wins h _ _) (·.2.2)⟩
  · rename_i h
    exact (or_iff_left (fun x => h ⟨x.1, x.2.1⟩)).symm

/-- A winning node has a path to checkmate. The search never has to decide
    dead positions, even when material alone cannot settle deadness. -/
theorem not_dead {b : Blocked} {c : Color} {p : Position} {k : Nat}
    (win : wins b c p k = true) : ¬ IsDeadPosition p := by
  intro dead
  rcases wins_spec.mp win with mate | ⟨lt, _, legal, _, branches⟩
  · exact not_checkmate_of_deadPosition dead mate.1
  have path : ∃ m, IsLegalMove p m ∧ Good b c p k m := by
    split at branches
    · exact branches
    · obtain ⟨m, hm⟩ := legal
      exact ⟨m, hm, branches m hm⟩
  obtain ⟨m, hm, good⟩ := path
  have hd : IsDeadPosition (applyMove p m) := by
    rintro ⟨q, hq, mate⟩
    exact dead ⟨q, .step m hm hq, mate⟩
  rcases good_iff.mp good with mate | ⟨_, _, w⟩
  · exact not_checkmate_of_deadPosition hd mate.1
  · exact not_dead w hd
termination_by stateMeasure ⟨p, k, []⟩
decreasing_by exact stateMeasure_lt_of_legalMove (s := ⟨p, k, []⟩) lt hm

/-- Choose a move that preserves the win, or one that refutes it when
    looking for a defense. The default is unreachable on required turns. -/
def pick (b : Blocked) (c : Color) (p : Position) (k : Nat) (want : Bool) : Move :=
  ((legalMoves p).find? (fun m => decide (Good b c p k m) == want)).getD
    ⟨Square.a1, Square.a1, none⟩

theorem pick_spec {b : Blocked} {c : Color} {p : Position} {k : Nat} {want : Bool}
    (h : ∃ m, IsLegalMove p m ∧ decide (Good b c p k m) = want) :
    IsLegalMove p (pick b c p k want) ∧ decide (Good b c p k (pick b c p k want)) = want := by
  unfold pick
  cases he : (legalMoves p).find? (fun m => decide (Good b c p k m) == want) with
  | none =>
    obtain ⟨m, hm, eq⟩ := h
    exact absurd (beq_iff_eq.mpr eq)
      (List.find?_eq_none.mp he m ((mem_legalMoves_iff _ _).mpr hm))
  | some m =>
    have found := List.find?_some he
    exact ⟨(mem_legalMoves_iff _ _).mp (List.mem_of_find?_eq_some he),
      beq_iff_eq.mp found⟩

/-- Pick a single winning move per position, independent of the actual
    clock and the history acquired during play. -/
def attack (b : Blocked) (c : Color) : Strategy c :=
  fun s => .move (pick b c s.position (latest b c s.position 149) true)

/-- At the root, two occurrences block a return but do not justify an
    immediate claim. Strict decrease of stateMeasure distinguishes every
    later turn from this one without reading any new history. -/
def claimLimit (s : GameState) : Nat :=
  if 3 ≤ repetitionCount s then stateMeasure s + 1 else stateMeasure s

def Request (b : Blocked) (limit : Nat) (s : GameState) : Prop :=
  100 ≤ s.halfMoveClock ∨ (b (positionKey s.position) = true ∧ stateMeasure s < limit)

instance (b : Blocked) (limit : Nat) (s : GameState) : Decidable (Request b limit s) := by
  unfold Request
  infer_instance

/-- The defense uses the fixed set and a single root threshold. Even the
    two kinds of claim can be executed without the evolving history. -/
def defend (b : Blocked) (c : Color) (limit : Nat) : Strategy c.opponent :=
  fun s =>
    if Request b limit s then .claimDrawNow
    else
      let m := pick b c s.position s.halfMoveClock false
      if Request b limit (stepState s m) then .claimDrawWithMove m else .move m

theorem defend_history_independent (b : Blocked) (c : Color) (limit : Nat)
    (p : Position) (k : Nat) (h h' : List PositionKey) :
    defend b c limit ⟨p, k, h⟩ = defend b c limit ⟨p, k, h'⟩ := rfl

end SolveChess.Frozen
