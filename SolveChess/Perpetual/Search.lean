import SolveChess.Perpetual

/-! # Search for a forced cycle and export its proof

At a position in the proposed line choose the recorded move.
Elsewhere try the proposed mating moves. Only the checked choices
matter. Discovery can fail if more than one move avoids mate in one.
-/

namespace SolveChess.Perpetual

open Bounds Horizon

/-- Compare the raw fields too, so the certificate can use actual
    position equality even on a board with a stale en passant target. -/
def same (p q : Position) : Bool :=
  p.sideToMove == q.sideToMove && p.castling == q.castling && p.enPassant == q.enPassant &&
    decide (∀ sq, p.board sq = q.board sq)

theorem same_iff {p q : Position} : same p q = true ↔ p = q := by
  simp only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨side, rights⟩, ep⟩, cells⟩
    have board := Board.ext cells
    cases p
    cases q
    simp only [Position.mk.injEq]
    exact ⟨board, side, rights, ep⟩
  · rintro rfl
    simp

abbrev Book := List (Position × Move)

def record : Position → List Move → Book
  | _, [] => []
  | p, m :: ms => (p, m) :: record (applyMove p m) ms

def present (rows : Book) (p : Position) : Bool :=
  rows.any fun e => same e.1 p

def mates (p : Position) (m : Move) : Bool :=
  okMove p m && !noMate p.sideToMove (applyMove p m)

def choose (rows : Book) (hints : List Move) (p : Position) : Move :=
  match rows.find? (fun e => same e.1 p) with
  | some e => e.2
  | none =>
    match hints with
    | [m] => m
    | _ => (hints.find? (mates p)).getD ⟨Square.a1, Square.a1, none⟩

def checkBook (p : Position) (rows : Book) (hints : List Move) : Bool :=
  let d := choose rows hints
  present rows p && rows.all fun e =>
    test d e.1 && present rows (applyMove e.1 (d e.1))

theorem check_closed {p : Position} {rows : Book} {hints : List Move}
    (yes : checkBook p rows hints = true) :
    Closed (fun q => present rows q = true) (choose rows hints) := by
  simp only [checkBook, Bool.and_eq_true, List.all_eq_true] at yes
  have both (q : Position) (mem : present rows q = true) :
      test (choose rows hints) q = true ∧
      present rows (applyMove q (choose rows hints q)) = true := by
    obtain ⟨⟨r, m⟩, row, eq⟩ := List.any_eq_true.mp mem
    have e : r = q := same_iff.mp eq
    subst r
    exact yes.2 (q, m) row
  exact ⟨fun q h => (both q h).1, fun q h => (both q h).2⟩

def check (p : Position) (moves hints : List Move) : Bool :=
  checkBook p (record p moves) hints

def solve (s : GameState) (moves hints : List Move)
    (ok : check s.position moves hints = true) : SolutionFrom s :=
  (check_closed ok).solution ((Bool.and_eq_true _ _).mp ok).1

/-- Look for a unique move with no mating reply, collecting the
    punishment for every alternative. Stop at the second survivor. -/
private def candidate (p : Position) (hints : List Move) : Option (Move × List Move) := Id.run do
  let mut found := none
  let mut strikes := hints
  for a in fastLegalMoves p do
    let q := applyMove p a
    if strikes.any (mates q) then continue
    if let some hit := (fastLegalMoves q).find? (fun m => !noMate q.sideToMove (applyMove q m)) then
      strikes := hit :: strikes
    else
      if found.isSome then return none
      found := some a
  return found.map fun a => (a, strikes)

/-- Only successful certificates are returned. The length bound
    counts distinct boards with turn, castling and en passant fields. -/
def discover (root : Position) (limit : Nat) : Option (List Move × List Move) := Id.run do
  let mut p := root
  let mut visited := []
  let mut moves := []
  let mut hints := []
  for _ in [:limit] do
    let some (a, next) := candidate p hints | return none
    hints := next
    visited := p :: visited
    moves := a :: moves
    p := applyMove p a
    if visited.any (same p) then
      let line := moves.reverse
      if check root line hints then return some (line, hints)
      return none
  return none

def copies (s : GameState) :=
  (s.history.filter (sameKey (positionKey s.position))).length

theorem copies_eq (s : GameState) : repetitionCount s = copies s := by
  have eq (x : PositionKey) : sameKey x = fun y => y == x := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [sameKey_iff, beq_iff_eq, eq_comm]
  simp [copies, eq, repetitionCount, List.count, List.countP_eq_length_filter]

/-- Prefixes leading to a perpetual may have repeated positions.
    Check the actual count before every move, including the first. -/
def pathOK : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms => decide (copies s < 5) && decide (s.halfMoveClock < 150) &&
      okMove s.position m && pathOK (stepState s m) ms

theorem legal_path {s : GameState} {ms : List Move} (ok : pathOK s ms = true)
    (alive : ¬ IsDeadPosition (ms.foldl stepState s).position) : LegalLine s ms := by
  suffices LegalLine s ms ∧ ¬ IsDeadPosition s.position from this.1
  induction ms generalizing s with
  | nil => exact ⟨trivial, alive⟩
  | cons m ms ih =>
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq, ← copies_eq] at ok
    obtain ⟨⟨⟨small, clock⟩, valid⟩, tail⟩ := ok
    obtain ⟨line, here⟩ := ih tail alive
    have leg := Contact.legal_ok valid
    have now := Ongoing.of_legalMove leg here small clock
    exact ⟨⟨⟨now, leg⟩, line⟩, now.not_deadPosition⟩

end SolveChess.Perpetual
