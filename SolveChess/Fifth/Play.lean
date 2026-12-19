import SolveChess.Fifth.Sound

/-! # Playing the defense without a transcript

The checker can use an attacking move as a hint for its reply.
The player sees just the current position at each stage. Prefer
the usual reply and search the legal moves if necessary.
-/

namespace SolveChess.Fifth

open Horizon Shelter Contact Square

variable {c : Color} {p : Position} {d m : Move} {n : Nat}

/-- Use the certificate's own legality test on the preferred move.
    Search the actual legal moves if that preference fails. -/
def select (p : Position) (hint : Move) (accept : Move → Bool) : Move :=
  if accept hint then hint else ((fastLegalMoves p).find? accept).getD hint

private theorem selects {hint : Move} {accept : Move → Bool}
    (leg : IsLegalMove p d) (ok : accept d = true) :
    accept (select p hint accept) = true := by
  unfold select
  split
  · assumption
  cases eq : (fastLegalMoves p).find? accept with
  | some m => exact List.find?_some eq
  | none => exact (List.find?_eq_none.mp eq d ((mem_fastLegalMoves_iff _ _).mpr leg) ok).elim

def chooseThird (c : Color) (p : Position) : Move :=
  let hint := if fork c p.board then flank c
    else if matchesBoard c p.board then middle c else reply c p
  select p hint (afterThree c p)

/-- Meet the diagonal check with the g-pawn and the file check
    by returning home. Walking forward can lose on turn six. -/
def preferFourth (c : Color) (b : Board) : Move :=
  let (k, q, u, v) := if c = .white then (f7, h5, g7, g6) else (f2, h4, g2, g3)
  let queen := some (⟨c, .queen⟩ : Piece)
  if b k == some ⟨c.opponent, .king⟩ then
    if b q == queen then ⟨u, v, none⟩
    else if b (if c = .white then f3 else f6) == queen then ⟨k, home c, none⟩
    else middle c
  else middle c

def chooseFourth (c : Color) (p : Position) : Move :=
  if matchesBoard c p.board then flank c
  else select p (preferFourth c p.board) (Fifth.survives p)

theorem selected (ok : afterThree c p d = true) :
    afterThree c p (chooseThird c p) = true :=
  selects (legal_ok ((Bool.and_eq_true _ _).mp ok).1) ok

private theorem final (turn : p.sideToMove = c.opponent)
    (ok : matchesBoard c p.board = true ∨ ∃ d, Fifth.survives p d = true) :
    Holds c (chooseFourth c) 2 p := by
  have ne : p.sideToMove ≠ c := by simp [turn]
  rw [Holds, if_neg ne]
  by_cases intact : matchesBoard c p.board = true
  · obtain ⟨fit, loc⟩ := matches_iff.mp intact
    have safe := Shelter.defend fit loc turn
    rw [Holds, if_neg ne] at safe
    rw [show chooseFourth c p = flank c by simp [chooseFourth, intact]]
    have next : (applyMove p (flank c)).sideToMove = c := by simp [applyMove, turn]
    have tail := safe.2
    rw [Holds, if_pos next] at tail ⊢
    exact ⟨safe.1, tail⟩
  obtain ⟨m, yes⟩ := ok.resolve_left intact
  have chosen : Fifth.survives p (chooseFourth c p) = true := by
    rw [chooseFourth, if_neg intact]
    exact selects (legal_ok ((Bool.and_eq_true _ _).mp yes).1) yes
  obtain ⟨legal, safe⟩ := (Bool.and_eq_true _ _).mp chosen
  refine ⟨legal_ok legal, ?_⟩
  have next : (applyMove p (chooseFourth c p)).sideToMove = c := by simp [applyMove, turn]
  rw [Holds, if_pos next]
  intro a leg
  have h := last_sound safe leg
  rw [next] at h
  exact h

theorem finish_three (turn : p.sideToMove = c.opponent) (ok : afterThree c p d = true) :
    Holds c (chooseFourth c) 3 (applyMove p d) := by
  let q := applyMove p d
  have side : q.sideToMove = c := by simp [q, applyMove, turn]
  change Holds c (chooseFourth c) 3 q
  rw [Holds, if_pos side]
  intro a leg
  apply final (by simp [applyMove, side])
  have good := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 a (attacks_complete leg)
  have valid : okMove q a = true := by
    simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, Fast.fastInCheck_iff]
    exact leg
  have main := ((Bool.or_eq_true _ _).mp good).resolve_right fun bad =>
    Bool.false_ne_true (((Bool.not_eq_true' _).mp bad).symm.trans valid)
  split at main
  · rename_i fit
    obtain ⟨ep, intact⟩ := (Bool.and_eq_true _ _).mp fit
    rcases (Bool.or_eq_true _ _).mp main with keep | survives
    · exact .inl (preserves_sound side (Option.isNone_iff_eq_none.mp ep) intact keep leg)
    · exact .inr ⟨_, survives⟩
  · obtain ⟨m, _, yes⟩ := List.any_eq_true.mp main
    exact .inr ⟨m, yes⟩

theorem through_third (ok : route c n p = true) : Holds c start (n+1) p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨turn, safe⟩ := third_sound ok
    rw [Holds, if_pos turn] at safe ⊢
    exact fun _ leg => (safe _ leg).notMate
  | succ n ih =>
    rw [route] at ok
    rw [Holds]
    split at ok <;> rename_i turn
    · rw [if_pos turn]
      exact fun _ leg => ih (List.all_eq_true.mp ok _ (attacks_complete leg))
    · rw [if_neg turn]
      obtain ⟨leg, next⟩ := (Bool.and_eq_true _ _).mp ok
      exact ⟨legal_ok leg, ih next⟩

end SolveChess.Fifth
