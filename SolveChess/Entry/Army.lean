import SolveChess.Contact.Count

/-! # Counting the two armies separately

A legal move preserves the moving side's count. A capture lowers
the other side's count by exactly one. Both counts include kings.
-/

namespace SolveChess.Entry

open Contact

def army (c : Color) (b : Board) : Board :=
  ⟨fun s => (b s).filter fun x => x.color == c⟩

def size (c : Color) (b : Board) : Nat := count (army c b)

theorem split_count (c : Color) (b : Board) : size c b + size c.opponent b = count b := by
  simp only [size, count_eq]
  induction Square.all with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have here : ((army c b) s).isSome.toNat + ((army c.opponent b) s).isSome.toNat =
        (b s).isSome.toNat := by
      cases eq : b s with
      | none => simp [army, eq]
      | some x => cases c <;> cases col : x.color <;> simp [army, eq, col, Color.opponent]
    omega

private theorem army_set (c : Color) (b : Board) (s : Square) (x : Option Piece) :
    army c (b.set s x) = (army c b).set s (x.filter fun y => y.color == c) := by
  apply Board.ext
  intro t
  by_cases e : t = s
  · simp [army, e]
  · simp [army, e]

variable {p : Position} {m : Move}

set_option maxHeartbeats 650000

private theorem keep_castle (castle : IsCastleMove p m) :
    size p.sideToMove (applyMove p m).board = size p.sideToMove p.board := by
  obtain ⟨_, opts⟩ := castle
  cases side : p.sideToMove <;>
    simp only [side, effectiveCastling, decide_eq_true_eq] at opts <;>
    rcases opts with
      ⟨⟨_, king, rook⟩, src, dst, re, ke, _⟩ |
      ⟨⟨_, king, rook⟩, src, dst, _, ke, re, _⟩
  all_goals
    simp +decide only [size, applyMove, applyBoard, src, dst, king, army_set,
      Option.filter_some, Option.filter_none, if_true, if_false]
    apply count_castle
    · simp [army, king, Option.filter]
    · simp [army, rook, Option.filter]
    · simp [army, ke]
    · simp [army, re]
    · decide

private theorem keep_ep (ep : IsEnPassantMove p m) :
    size p.sideToMove (applyMove p m).board = size p.sideToMove p.board := by
  obtain ⟨src, df, _, empty, _, pawn, _⟩ := ep
  let v : Square := ⟨m.toSq.file, m.fromSq.rank⟩
  have away : v ≠ m.fromSq := by
    intro e
    have same := congrArg Square.file e
    change m.toSq.file = m.fromSq.file at same
    simp [Square.fileDiff, same] at df
  have clear : ((army p.sideToMove p.board).set m.fromSq none).set v none =
      (army p.sideToMove p.board).set m.fromSq none := by
    apply Board.ext
    intro t
    by_cases eq : t = v
    · change p.board v = _ at pawn
      simp [eq, away, army, pawn, Option.filter_some]
    · exact Board.set_ne _ _ eq
  simp only [size, applyMove, applyBoard, src, df, empty]
  simp [army_set, Option.filter_some, clear, ← show v = ⟨m.toSq.file, m.fromSq.rank⟩ from rfl]
  exact count_shuffle (x := ⟨p.sideToMove, .pawn⟩) (by simp [army, src, Option.filter_some]) (by simp [army, empty])

theorem keep_moving (leg : IsLegalMove p m) :
    size p.sideToMove (applyMove p m).board = size p.sideToMove p.board := by
  by_cases big : IsCastleMove p m
  · exact keep_castle big
  by_cases ep : IsEnPassantMove p m
  · exact keep_ep ep
  obtain ⟨k, src⟩ := Shelter.source rfl leg
  have vacant : army p.sideToMove p.board m.toSq = none := by
    have ok := leg.1.2.1
    cases e : p.board m.toSq with
    | none => simp [army, e]
    | some x =>
      simp only [e] at ok
      simp [army, e, ok.1, Option.filter_some]
  simp [size, normal_board leg big ep src, army_set, Option.filter_some]
  exact count_shuffle (x := ⟨p.sideToMove, k⟩) (by simp [army, src, Option.filter_some]) vacant

theorem count_other (leg : IsLegalMove p m) :
    size p.sideToMove.opponent (applyMove p m).board + (isCapture p m).toNat =
      size p.sideToMove.opponent p.board := by
  have total := count_move leg
  rw [← split_count p.sideToMove, ← split_count p.sideToMove p.board, keep_moving leg] at total
  omega

theorem opening_size (c : Color) : size c initialPosition.board = 16 := by
  cases c <;> decide +kernel

end SolveChess.Entry
