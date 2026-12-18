import SolveChess.Rules

/-!
# Full Chess Game State, Automatic Endings, and Draw Claims

This module formalizes the stateful part of the 2023 FIDE Laws of Chess:
- `GameState`: position, halfmove clock (50/75-move rules), and repetition history
- `AutomaticOutcome`: checkmate (Art. 5.1.1), stalemate (Art. 5.2.1), dead position
  (Art. 5.2.2), fivefold repetition (Art. 9.6.1), and 75-move rule (Art. 9.6.2),
  with checkmate taking precedence
- `Action`: playing a legal move, claiming a draw immediately (Art. 9.2.2 / 9.3.2),
  or claiming a draw via a declared legal move (Art. 9.2.1 / 9.3.1)
- `ReachableState`: game states legally reachable from `initialState`
- `LegalLine`, `replay` and `replayFrom` reconstruct states from certified move lists
-/

namespace SolveChess

/-- Raw game state, including the halfmove clock and repetition history.
    Use `ReachableState` for claims about actual play from the initial position.
    Constructing this record alone does not validate its fields. -/
structure GameState where
  position : Position
  /-- Halfmoves (plies) elapsed since the last pawn move or capture.
      `100` corresponds to 50 full moves by each side; `150` to 75 full moves. -/
  halfMoveClock : Nat
  /-- All `PositionKey`s that have occurred in the game so far, including the current
      position (most recent first). -/
  history : List PositionKey
  deriving DecidableEq

/-- The standard starting game state: White to move, clock at 0, and history
    containing only the initial position. -/
def initialState : GameState where
  position := initialPosition
  halfMoveClock := 0
  history := [positionKey initialPosition]

/-- Whether `m` moves a pawn in `pos`. -/
def isPawnMove (pos : Position) (m : Move) : Bool :=
  match pos.board m.fromSq with
  | some p => p.kind == .pawn
  | none => false

/-- Whether `m` captures a piece in `pos` (normal capture or en passant). -/
def isCapture (pos : Position) (m : Move) : Bool :=
  (pos.board m.toSq).isSome || decide (IsEnPassantMove pos m)

/-- Whether `m` resets the 50/75-move halfmove clock (pawn move or capture). -/
def resetsHalfMoveClock (pos : Position) (m : Move) : Bool :=
  isPawnMove pos m || isCapture pos m

/-- Apply a move without checking legality or whether the game is over.
    Use `replay` to build a reachable state from a certified move list. -/
def stepState (s : GameState) (m : Move) : GameState :=
  let nextPos := applyMove s.position m
  { position := nextPos
    halfMoveClock := if resetsHalfMoveClock s.position m then 0 else s.halfMoveClock + 1
    history := positionKey nextPos :: s.history }

/-- Number of times the current position (in the FIDE Art. 9.2.3 sense) has appeared
    in the game history so far. -/
def repetitionCount (s : GameState) : Nat :=
  s.history.count (positionKey s.position)

/-! ## Game Outcomes and Automatic Endings -/

/-- The three possible results of a chess game. -/
inductive Outcome where
  | whiteWins
  | draw
  | blackWins
  deriving DecidableEq, Repr

/-- The winning outcome for color `c`. -/
def winnerOf : Color → Outcome
  | .white => .whiteWins
  | .black => .blackWins

@[simp] theorem winnerOf_white : winnerOf .white = .whiteWins := rfl
@[simp] theorem winnerOf_black : winnerOf .black = .blackWins := rfl

theorem winnerOf_ne_draw (c : Color) : winnerOf c ≠ .draw := by
  cases c <;> decide

theorem winnerOf_ne_opponent (c : Color) : winnerOf c ≠ winnerOf c.opponent := by
  cases c <;> decide

/-- Predicate for outcomes that are a win for `c`. -/
def Outcome.winsFor (c : Color) (o : Outcome) : Prop :=
  o = winnerOf c

/-- Predicate for outcomes that are at least a draw (win or draw) for `c`. -/
def Outcome.atLeastDrawFor (c : Color) (o : Outcome) : Prop :=
  o = winnerOf c ∨ o = .draw

/-- Automatic game-ending conditions under the 2023 FIDE Laws of Chess
    (excluding clocks, resignations, agreed draws, and tournament procedures).
    Checkmate takes precedence over automatic draws (Art. 5.1.1, 9.6.2). -/
inductive AutomaticOutcome : GameState → Outcome → Prop where
  | checkmate {s : GameState} :
      IsCheckmate s.position →
      AutomaticOutcome s (winnerOf s.position.sideToMove.opponent)
  | stalemate {s : GameState} :
      IsStalemate s.position →
      AutomaticOutcome s .draw
  | deadPosition {s : GameState} :
      IsDeadPosition s.position →
      AutomaticOutcome s .draw
  | fivefoldRepetition {s : GameState} :
      ¬ IsCheckmate s.position →
      repetitionCount s ≥ 5 →
      AutomaticOutcome s .draw
  | seventyFiveMoveRule {s : GameState} :
      ¬ IsCheckmate s.position →
      s.halfMoveClock ≥ 150 →
      AutomaticOutcome s .draw

/-- Automatic outcomes are unique: a game state cannot simultaneously end
    with two different automatic outcomes. -/
theorem AutomaticOutcome.unique {s : GameState} {o₁ o₂ : Outcome}
    (h₁ : AutomaticOutcome s o₁) (h₂ : AutomaticOutcome s o₂) : o₁ = o₂ := by
  cases h₁ with
  | checkmate hcm₁ =>
    cases h₂ with
    | checkmate _ => rfl
    | stalemate hst => exact absurd ⟨hcm₁, hst⟩ (not_checkmate_and_stalemate s.position)
    | deadPosition hd => exact absurd hcm₁ (not_checkmate_of_deadPosition hd)
    | fivefoldRepetition hncm _ => exact absurd hcm₁ hncm
    | seventyFiveMoveRule hncm _ => exact absurd hcm₁ hncm
  | stalemate hst₁ =>
    cases h₂ with
    | checkmate hcm₂ => exact absurd ⟨hcm₂, hst₁⟩ (not_checkmate_and_stalemate s.position)
    | stalemate _ | deadPosition _ | fivefoldRepetition _ _ | seventyFiveMoveRule _ _ => rfl
  | deadPosition hd₁ =>
    cases h₂ with
    | checkmate hcm₂ => exact absurd hcm₂ (not_checkmate_of_deadPosition hd₁)
    | stalemate _ | deadPosition _ | fivefoldRepetition _ _ | seventyFiveMoveRule _ _ => rfl
  | fivefoldRepetition hncm₁ _ =>
    cases h₂ with
    | checkmate hcm₂ => exact absurd hcm₂ hncm₁
    | stalemate _ | deadPosition _ | fivefoldRepetition _ _ | seventyFiveMoveRule _ _ => rfl
  | seventyFiveMoveRule hncm₁ _ =>
    cases h₂ with
    | checkmate hcm₂ => exact absurd hcm₂ hncm₁
    | stalemate _ | deadPosition _ | fivefoldRepetition _ _ | seventyFiveMoveRule _ _ => rfl

/-- A game state is ongoing iff no automatic game-ending condition holds. -/
def Ongoing (s : GameState) : Prop :=
  ¬ ∃ o : Outcome, AutomaticOutcome s o

theorem Ongoing.not_checkmate {s : GameState} (h : Ongoing s) : ¬ IsCheckmate s.position :=
  fun hcm => h ⟨_, AutomaticOutcome.checkmate hcm⟩

theorem Ongoing.not_stalemate {s : GameState} (h : Ongoing s) : ¬ IsStalemate s.position :=
  fun hst => h ⟨_, AutomaticOutcome.stalemate hst⟩

theorem Ongoing.not_deadPosition {s : GameState} (h : Ongoing s) : ¬ IsDeadPosition s.position :=
  fun hd => h ⟨_, AutomaticOutcome.deadPosition hd⟩

theorem Ongoing.hasLegalMove {s : GameState} (h : Ongoing s) : HasLegalMove s.position := by
  by_cases hleg : HasLegalMove s.position
  · exact hleg
  · by_cases hchk : InCheck s.position.board s.position.sideToMove
    · exact absurd ⟨hchk, hleg⟩ h.not_checkmate
    · exact absurd ⟨hchk, hleg⟩ h.not_stalemate

theorem Ongoing.repetitionCount_lt {s : GameState} (h : Ongoing s) : repetitionCount s < 5 := by
  by_cases hlt : repetitionCount s < 5
  · exact hlt
  · exact absurd ⟨_, AutomaticOutcome.fivefoldRepetition h.not_checkmate (Nat.le_of_not_lt hlt)⟩ h

theorem Ongoing.halfMoveClock_lt {s : GameState} (h : Ongoing s) : s.halfMoveClock < 150 := by
  by_cases hlt : s.halfMoveClock < 150
  · exact hlt
  · exact absurd ⟨_, AutomaticOutcome.seventyFiveMoveRule h.not_checkmate (Nat.le_of_not_lt hlt)⟩ h

/-- A legal continuation where mate remains possible rules out mate, stalemate
    and a dead position at the source. The two bounds exclude automatic draws. -/
theorem Ongoing.of_legalMove {s : GameState} {m : Move}
    (hm : IsLegalMove s.position m) (hlive : ¬ IsDeadPosition (stepState s m).position)
    (hrep : repetitionCount s < 5) (hclock : s.halfMoveClock < 150) : Ongoing s := by
  rintro ⟨_, h⟩
  cases h with
  | checkmate h => exact h.2 ⟨m, hm⟩
  | stalemate h => exact h.2 ⟨m, hm⟩
  | deadPosition h =>
    apply hlive
    rintro ⟨q, hpath, hmate⟩
    exact h ⟨q, .step m hm hpath, hmate⟩
  | fivefoldRepetition _ h => exact Nat.not_le_of_lt hrep h
  | seventyFiveMoveRule _ h => exact Nat.not_le_of_lt hclock h

/-! ## Player Actions and Claimable Draws (FIDE Art. 9.2 & 9.3) -/

/-- Whether the player to move may immediately claim a draw (FIDE Art. 9.2.2 or 9.3.2):
    either the current position has appeared at least 3 times, or 50 consecutive
    full moves (100 plies) have been completed without a pawn move or capture. -/
def CanClaimDrawNow (s : GameState) : Prop :=
  repetitionCount s ≥ 3 ∨ s.halfMoveClock ≥ 100

instance decidableCanClaimDrawNow (s : GameState) : Decidable (CanClaimDrawNow s) := by
  unfold CanClaimDrawNow
  infer_instance

/-- Whether declaring and intending to play `m` supports a valid draw claim
    (FIDE Art. 9.2.1 or 9.3.1): the resulting position would appear for at least
    the 3rd time, or would complete at least 50 full moves (100 plies) without a
    pawn move or capture. -/
def CanClaimDrawAfter (s : GameState) (m : Move) : Prop :=
  let s' := stepState s m
  repetitionCount s' ≥ 3 ∨ s'.halfMoveClock ≥ 100

instance decidableCanClaimDrawAfter (s : GameState) (m : Move) :
    Decidable (CanClaimDrawAfter s m) := by
  unfold CanClaimDrawAfter
  dsimp only
  infer_instance

/-- An action chosen by the player to move in an ongoing game state. -/
inductive Action where
  /-- Play a legal move on the board. -/
  | move (m : Move)
  /-- Claim a draw immediately by threefold repetition (Art. 9.2.2) or 50-move rule (Art. 9.3.2). -/
  | claimDrawNow
  /-- Claim a draw by declaring a legal move that would satisfy threefold repetition
      (Art. 9.2.1) or the 50-move rule (Art. 9.3.1). -/
  | claimDrawWithMove (m : Move)
  deriving DecidableEq, Repr

/-- Conditions on the move or claim itself, assuming play is ongoing. -/
def Action.ValidIn (a : Action) (s : GameState) : Prop :=
  match a with
  | .move m => IsLegalMove s.position m
  | .claimDrawNow => CanClaimDrawNow s
  | .claimDrawWithMove m => IsLegalMove s.position m ∧ CanClaimDrawAfter s m

/-- An action is legal if play is ongoing and the move or claim is valid. -/
def IsLegalAction (s : GameState) (a : Action) : Prop :=
  Ongoing s ∧ a.ValidIn s

/-- Game states reachable from `initialState` by legal moves while the game is ongoing. -/
inductive ReachableState : GameState → Prop where
  | initial : ReachableState initialState
  | step {s : GameState} (m : Move) :
      ReachableState s →
      Ongoing s →
      IsLegalMove s.position m →
      ReachableState (stepState s m)

/-- A line is legal from `s` iff each move is legal in the ongoing state where it is played. -/
def LegalLine : GameState → List Move → Prop
  | _, [] => True
  | s, m :: ms => IsLegalAction s (.move m) ∧ LegalLine (stepState s m) ms

theorem ReachableState.replay {s : GameState} {ms : List Move}
    (hs : ReachableState s) (h : LegalLine s ms) :
    ReachableState (ms.foldl stepState s) := by
  induction ms generalizing s with
  | nil => exact hs
  | cons m ms ih =>
    obtain ⟨⟨hong, hleg⟩, rest⟩ := h
    exact ih (.step m hs hong hleg) rest

theorem LegalLine.append {s : GameState} {xs ys : List Move}
    (hx : LegalLine s xs) (hy : LegalLine (xs.foldl stepState s) ys) :
    LegalLine s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact hy
  | cons m ms ih => exact ⟨hx.1, ih hx.2 hy⟩

/-- Every reachable state can be reconstructed by replaying a legal line. -/
theorem ReachableState.exists_legalLine {s : GameState} (hs : ReachableState s) :
    ∃ ms, LegalLine initialState ms ∧ ms.foldl stepState initialState = s := by
  induction hs with
  | initial => exact ⟨[], trivial, rfl⟩
  | step m _ hong hm ih =>
    obtain ⟨ms, hms, rfl⟩ := ih
    exact ⟨ms ++ [m], hms.append (ys := [m]) ⟨⟨hong, hm⟩, trivial⟩, by simp⟩

/-- Continue a certified game from any reachable state. -/
def replayFrom (s : {t : GameState // ReachableState t}) (ms : List Move)
    (h : LegalLine s.val ms) : {t : GameState // ReachableState t} :=
  ⟨ms.foldl stepState s.val, s.property.replay h⟩

@[simp] theorem replayFrom_val (s : {t : GameState // ReachableState t})
    (ms : List Move) (h : LegalLine s.val ms) :
    (replayFrom s ms h).val = ms.foldl stepState s.val := rfl

/-- Reconstruct a state from a certified line. The board, clock, and history
    come from the moves, so callers cannot supply inconsistent fields. -/
def replay (ms : List Move) (h : LegalLine initialState ms) :
    {s : GameState // ReachableState s} :=
  replayFrom ⟨initialState, .initial⟩ ms h

@[simp] theorem replay_val (ms : List Move) (h : LegalLine initialState ms) :
    (replay ms h).val = ms.foldl stepState initialState := rfl

end SolveChess
