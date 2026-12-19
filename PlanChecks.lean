import SolveChess.Corner
import SolveChess.ClockProfile
import SolveChess.BoundExamples
import SolveChess.DrawExamples
import SolveChess.FastMoves

/-! Executable regression checks for PLAN.md. These do not add axioms to the library. -/

open SolveChess SolveChess.Square

namespace PlanChecks

def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

/-! ## Queen ending. Enumerate mate-in-two moves and test draw claims separately. -/

def queenPosition (q bk : Square) : Position :=
  ⟨((Board.empty.set c6 (some ⟨.white, .king⟩)).set q (some ⟨.white, .queen⟩)).set
    bk (some ⟨.black, .king⟩), .white, .none, none⟩

def fresh (p : Position) (clock : Nat) : GameState := ⟨p, clock, [positionKey p]⟩

def root := queenPosition h2 a7
def qc7 : Move := ⟨h2, c7, none⟩
def ka8 : Move := ⟨a7, a8, none⟩
def ka6 : Move := ⟨a7, a6, none⟩
def qb2 : Move := ⟨h2, b2, none⟩
def qh8 : Move := ⟨h2, h8, none⟩

def declaration (s : GameState) : Bool :=
  (legalMoves s.position).any fun m => decide (CanClaimDrawAfter s m)

-- Specialized to the clock-97 fixtures below. The first two plies cannot
-- reach 150 or a fifth occurrence. Checkmate on the third ply ends play.
def matesInTwo (s : GameState) : List Move :=
  (legalMoves s.position).filter fun m =>
    let t := stepState s m
    let replies := legalMoves t.position
    !replies.isEmpty && !decide (CanClaimDrawNow t) && replies.all fun reply =>
      let u := stepState t reply
      !decide (CanClaimDrawAfter t reply) && (legalMoves u.position).any fun finish =>
        decide (IsCheckmate (applyMove u.position finish))

def checkMates (s : GameState) (expected : List Move) : IO Unit := do
  let actual := matesInTwo s
  check (actual.length == expected.length && expected.all actual.contains)
    s!"Expected {repr expected}, found {repr actual}"

-- A declaration and a capture into bare kings are equally good defenses.
def drawingReply (s : GameState) : Action → Bool
  | .claimDrawWithMove m => decide (IsLegalMove s.position m ∧ CanClaimDrawAfter s m)
  | .move m => decide (IsLegalMove s.position m ∧
      OnlyNonAdjacentKings (applyMove s.position m).board)
  | .claimDrawNow => false

def checkQueen : IO Unit := do
  let moves := legalMoves root
  check (moves.length == 27 && moves.all fun m => !decide (IsCheckmate (applyMove root m)))
    "Expected 27 choices and no mate in one"
  let start := fresh root 97
  let t := stepState start qc7
  let replies := legalMoves t.position
  check (replies.length == 2 && replies.contains ka8 && replies.contains ka6)
    "Unexpected reply to Qc7+"
  for (reply, dst) in [(ka8, b7), (ka6, b6)] do
    let u := stepState t reply
    let finish : Move := ⟨c7, dst, none⟩
    let v := stepState u finish
    check (decide (IsLegalMove u.position finish ∧ IsCheckmate v.position) &&
      v.halfMoveClock == 100) "Expected checkmate at 100"
  let wins := [qb2, qc7, qh8]
  checkMates start wins
  for m in moves do
    let next := stepState (fresh root 98) m
    check (!decide (CanClaimDrawNow next) && declaration next)
      s!"Expected a declared claim after {repr m}"

  -- Return to the same position and clock by six legal moves.
  let qh2 : Move := ⟨c7, h2, none⟩
  let ka7 : Move := ⟨a8, a7, none⟩
  let mut shuffled := fresh (queenPosition c7 a8) 91
  for m in [qh2, ka7, qc7, ka8, qh2, ka7] do
    check (decide (IsLegalMove shuffled.position m ∧ ¬ CanClaimDrawNow shuffled) &&
      !declaration shuffled) s!"Illegal shuffle or premature claim at {repr m}"
    shuffled := stepState shuffled m
  check (shuffled.position == root && shuffled.halfMoveClock == 97 &&
    repetitionCount shuffled == 2 && !decide (CanClaimDrawNow shuffled)) "Bad shuffle"
  let repeated := stepState shuffled qc7
  check (!decide (CanClaimDrawNow repeated) && decide (CanClaimDrawAfter repeated ka8) &&
    repetitionCount (stepState repeated ka8) == 3) "Expected a claim by declaring Ka8"
  checkMates shuffled [qb2, qh8]

  -- Synthetic counterexample only. Seed two copies of a reply key per candidate.
  let mut history := []
  for m in wins do
    let p := applyMove root m
    let some r := (legalMoves p).head? | throw (IO.userError "Missing reply")
    let k := positionKey (applyMove p r)
    -- Block each winning first move in isolation, including whichever one
    -- the current move ordering would have picked first.
    let one := { start with history := k :: k :: start.history }
    let .move alt := Frozen.attack (Frozen.freeze one) .white one
      | throw (IO.userError "Expected an alternative win")
    check (alt != m && wins.contains alt && !declaration (stepState one alt))
      s!"Failed to avoid blocked move {repr m}"
    history := k :: k :: history
  let seeded := { start with history := positionKey root :: history }
  check (repetitionCount seeded == 1 && wins.all fun m => declaration (stepState seeded m))
    "Expected three repetition defenses"
  checkMates seeded []
  IO.println "Queen: 3, 2 and 0 mate-in-two moves at 97. All 27 moves allow a declaration at 98."

  -- Check a proposed byte at its two boundary clocks. The same root has
  -- a different value if the existing history blocks all three wins.
  let begin ← IO.monoMsNow
  for s in [start, shuffled] do
    let b := Frozen.freeze s
    check (Frozen.probe b root s.halfMoveClock == 98) "Search did not recover the clock cutoff"
    check (Frozen.check b root 98 && !Frozen.check b root 99) "Expected cutoff 97"
    check (Frozen.value s == .whiteWins) "Expected a win at halfmove 97"
    let .move m := Frozen.attack b .white s | throw (IO.userError "Expected an attacking move")
    check (wins.contains m && (s == start || m != qc7)) "Unexpected winning move"
    let draw := { s with halfMoveClock := 98 }
    let .draw _ _ black _ := Frozen.solve draw
      | throw (IO.userError "Expected a draw at halfmove 98")
    for a in moves do
      let next := stepState draw a
      check (drawingReply next (black next)) s!"Invalid defense after {repr a}"
    let qb8 := stepState draw ⟨h2, b8, none⟩
    check (drawingReply qb8 (.claimDrawWithMove ka6) &&
      drawingReply qb8 (.move ⟨a7, b8, none⟩)) "Expected both defenses to Qb8+"
  let .draw _ _ defend _ := Frozen.solve seeded
    | throw (IO.userError "Expected a draw when all wins are blocked")
  for m in wins do
    let next := stepState seeded m
    let .claimDrawWithMove reply := defend next
      | throw (IO.userError "Expected a repetition claim")
    let result := stepState next reply
    check (decide (IsLegalMove next.position reply) &&
      result.halfMoveClock < 100 && repetitionCount result ≥ 3)
      s!"Invalid repetition claim after {repr m}"
  let mateInOne := stepState (stepState (fresh root 98) qc7) ka8
  check (Frozen.value mateInOne == .whiteWins) "A claim at 100 is optional"
  check (Frozen.check (Frozen.freeze mateInOne) mateInOne.position 150) "Expected cutoff 149"
  let elapsed := (← IO.monoMsNow) - begin
  IO.println s!"Frozen search: queen outcomes, actions and cutoff bytes passed in {elapsed} ms"

/-! ## Bound tables. Check both queen certificates, corrupt them and play them out. -/

def checkBounds : IO Unit := do
  let empty : Frozen.Blocked := fun _ => false
  let begin ← IO.monoMsNow
  check (BoundExamples.winTable.checkLower empty .white) "The lower table was rejected"
  check (BoundExamples.drawTable.checkUpper empty .white) "The upper table was rejected"
  -- A bound of 99 at the root would claim a win at halfmove 98.
  let high := Bounds.Table.ofList
    [⟨BoundExamples.root, 99⟩, ⟨BoundExamples.afterCheck, 99⟩, ⟨BoundExamples.corner, 150⟩,
      ⟨BoundExamples.edge, 150⟩]
  check (!high.checkLower empty .white) "A lower bound one too high was accepted"
  let missing := Bounds.Table.ofList
    [⟨BoundExamples.root, 98⟩, ⟨BoundExamples.afterCheck, 99⟩, ⟨BoundExamples.corner, 150⟩]
  check (!missing.checkLower empty .white) "A table without the reply Ka6 was accepted"
  let replies := (legalMoves BoundExamples.root).map fun m =>
    (⟨applyMove BoundExamples.root m, 99⟩ : Bounds.Entry)
  let low := Bounds.Table.ofList (⟨BoundExamples.root, 97⟩ :: replies)
  check (!low.checkUpper empty .white) "An upper bound one too low was accepted"
  -- An index that finds nothing would hide this entry from both checks.
  let hidden : Bounds.Table := ⟨#[⟨BoundExamples.root, 999⟩], fun _ => none⟩
  check (!hidden.checkLower empty .white && !hidden.checkUpper empty .white)
    "A table whose index hides its only entry was accepted"
  -- The scan finds the first entry for a key, so the second one is hidden.
  let twice := Bounds.Table.ofList (BoundExamples.winTable.entries.toList ++ [⟨BoundExamples.root, 1⟩])
  check (!twice.checkLower empty .white) "A second entry for the root with another bound was accepted"
  let attack := Bounds.attack empty .white BoundExamples.winTable.lower
  for clock in [0, 50, 97] do
    let s := fresh BoundExamples.root clock
    let .move first := attack s | throw (IO.userError "Expected a move from the table")
    check (first == qc7) "Expected Qc7+"
    let t := stepState s first
    check (!declaration t) s!"Black could claim at clock {clock}"
    for r in legalMoves t.position do
      let u := stepState t r
      let .move last := attack u | throw (IO.userError "Expected a mating move")
      check (decide (IsLegalMove u.position last ∧ IsCheckmate (stepState u last).position))
        s!"No mate after {repr r} at clock {clock}"
  let draw := fresh BoundExamples.root 98
  let defend := Bounds.defend empty .white BoundExamples.drawTable.upper (Frozen.claimLimit draw)
  for a in legalMoves BoundExamples.root do
    let next := stepState draw a
    check (drawingReply next (defend next)) s!"Invalid table defense after {repr a}"
  let elapsed := (← IO.monoMsNow) - begin
  IO.println s!"Bound tables: 4 and 28 entries accepted, 5 bad tables rejected, play checked in {elapsed} ms"

/-! ## Rules beside tables. Play the queen draw from both sides. -/

def checkRules : IO Unit := do
  let empty : Frozen.Blocked := fun _ => false
  let s := fresh BoundExamples.root 98
  check (Bounds.loneKing .black BoundExamples.root == 0 &&
    Bounds.loneKing .white BoundExamples.root == 150) "Expected a bound only for the lone king"
  -- White faces a lone king, so any legal move keeps the draw.
  let white := Bounds.defend empty .black (Bounds.loneKing .black) (Frozen.claimLimit s)
  let .move first := white s | throw (IO.userError "Expected White to move at halfmove 98")
  check (decide (IsLegalMove s.position first)) "White's move is illegal"
  let t := stepState s first
  let black := Bounds.defend empty .white BoundExamples.drawTable.upper (Frozen.claimLimit s)
  check (drawingReply t (black t)) "Black did not secure the draw"
  -- Black still has only a king after each of White's 27 moves, so the rule
  -- keeps its bound of zero there.
  let lone := (legalMoves BoundExamples.root).all fun m =>
    Bounds.loneKing .black (applyMove BoundExamples.root m) == 0
  check lone "A White move gave Black a second piece"
  -- One proof can need another to discharge a move. Split the first entry
  -- off each example table and let the remaining entries serve as the rule.
  let split (name : String) (entries : List Bounds.Entry) (alone : Bounds.Table → Bool)
      (beside : Bounds.Table → (Position → Nat) → Bool)
      (read : Bounds.Table → Position → Nat) : IO Unit := do
    let first := Bounds.Table.ofList (entries.take 1)
    let rest := Bounds.Table.ofList (entries.drop 1)
    let fewer := Bounds.Table.ofList (entries.drop 2)
    check (!alone first) s!"{name}: the first entry passed without its support"
    check (alone rest) s!"{name}: the supporting entries were rejected"
    check (beside first (read rest)) s!"{name}: the first entry was rejected beside its support"
    check (!beside first (read fewer)) s!"{name}: the first entry passed with one supporting entry missing"
  split "Lower" BoundExamples.winTable.entries.toList (·.checkLower empty .white)
    (fun t rule => t.checkLowerWith empty .white rule) (·.lower)
  split "Upper" BoundExamples.drawTable.entries.toList (·.checkUpper empty .white)
    (fun t rule => t.checkUpperWith empty .white rule) (·.upper)
  IO.println "Rules: the lone-king bound and the 28-entry table give both sides of the draw at 98."
  IO.println "Rules: each example table's first entry passes only beside all of its supporting entries."

/-! ## Corner defense. Enumerate boards and turns, ignoring draw counters. -/

def boardFor (wk bk pawn : Square) : Board :=
  ((Board.empty.set wk (some ⟨.white, .king⟩)).set bk (some ⟨.black, .king⟩)).set
    pawn (some ⟨.white, .pawn⟩)

def corner : List Square := [a7, a8, b8]
def fileA : List Square := [a2, a3, a4, a5, a6, a7]

def inFamily (p : Position) : Bool :=
  let wk := Square.all.filter fun sq => p.board sq == some ⟨.white, .king⟩
  let bk := Square.all.filter fun sq => p.board sq == some ⟨.black, .king⟩
  let pawns := Square.all.filter fun sq => p.board sq == some ⟨.white, .pawn⟩
  match wk, bk, pawns with
  | [w], [b], [a] =>
    corner.contains b && fileA.contains a && p.board == boardFor w b a &&
      !decide (InCheck p.board p.sideToMove.opponent)
  | _, _, _ => false

def checkCorner : IO Unit := do
  let mut positions := 0
  let mut whiteTurns := 0
  let mut moves := 0
  let mut defenses := 0
  let mut stalemates := 0
  let mut captures := 0
  for pawn in fileA do
    for bk in corner do
      for wk in Square.all do
        if wk == bk || wk == pawn || bk == pawn then continue
        for turn in [Color.white, Color.black] do
          let p : Position := ⟨boardFor wk bk pawn, turn, .none, none⟩
          if decide (InCheck p.board turn.opponent) then continue
          positions := positions + 1
          if turn == .white then whiteTurns := whiteTurns + 1
          let choices := legalMoves p
          if choices.isEmpty then
            check (turn == .black && decide (IsStalemate p)) "Unexpected mate or White stalemate"
            check (Defense.lookup Corner.table p == none) "Stored move in a stalemate"
            stalemates := stalemates + 1
          else if turn == .white then
            for m in choices do
              check (inFamily (applyMove p m)) s!"White escaped with {repr m}"
              moves := moves + 1
          else
            let dst := if bk != a8 then a8 else if choices.contains ⟨bk, b8, none⟩ then b8 else a7
            let m : Move := ⟨bk, dst, none⟩
            check (choices.contains m) "Invalid defense"
            check (Defense.lookup Corner.table p == some m) "Stored move disagrees with corner rule"
            let q := applyMove p m
            if dst == pawn then
              let bare := (Board.empty.set wk (some ⟨.white, .king⟩)).set dst (some ⟨.black, .king⟩)
              check (q.board == bare && !decide (InCheck q.board .black)) "Not bare kings"
              captures := captures + 1
            else
              check (inFamily q) "Black left the corner"
            defenses := defenses + 1
  IO.println s!"Corner: {positions} boards and turns, {moves} White moves, {defenses} defenses, {captures} captures, {stalemates} stalemates"
  check (positions == 1910 && whiteTurns == 926 && moves == 6916 && defenses == 982 &&
    captures == 58 && stalemates == 2) "Corner counts changed"
  -- Cross-check the certificate against the independent enumeration above.
  check (Corner.table.length == positions) "Unexpected certificate size"
  let root := Corner.position e1 a8 a2 .white
  let start ← IO.monoMsNow
  check (Defense.check .black Corner.table root) "Rejected corner certificate"
  IO.println s!"Verified all {positions} corner rows in {(← IO.monoMsNow) - start} ms"
  let searchStart ← IO.monoMsNow
  let generated := Defense.search .black Corner.seed
  check (generated.length == positions) "Search lost part of the corner region"
  let verifyStart ← IO.monoMsNow
  check (Defense.check .black generated root) "Search produced an invalid certificate"
  let elapsed := (← IO.monoMsNow) - verifyStart
  IO.println s!"Found {positions} rows in {verifyStart - searchStart} ms, checked in {elapsed} ms"
  let p : Position := ⟨(boardFor d5 a8 a7).set b6 (some ⟨.white, .bishop⟩), .black, .none, none⟩
  check (legalMoves p == [⟨a8, b7, none⟩]) "Bishop counterexample failed"
  IO.println "With the bishop on b6 the only legal reply is Kb7."

/-! ## Reference move counts -/

-- The five additional fixtures all have White to move and no en passant target.
-- Only the board layout needs decoding. Reject malformed ranks and piece names.
def fixture (layout : String) (rights : CastlingRights) : IO Position := do
  let mut cells := #[]
  let rows := layout.splitOn "/"
  check (rows.length == 8) "Expected eight ranks"
  for row in rows.reverse do
    let start := cells.size
    for ch in row.toList do
      if '1' ≤ ch && ch ≤ '8' then
        cells := cells ++ Array.replicate (ch.toNat - '0'.toNat) none
      else
        let kind : PieceKind ← match ch.toLower with
          | 'k' => pure .king
          | 'q' => pure .queen
          | 'r' => pure .rook
          | 'b' => pure .bishop
          | 'n' => pure .knight
          | 'p' => pure .pawn
          | _ => throw (IO.userError s!"Unknown piece {ch}")
        cells := cells.push (some (Piece.mk (if ch.isUpper then .white else .black) kind))
    check (cells.size == start + 8) s!"Invalid rank {row}"
  return ⟨Board.mk (fun sq => cells[sq.rank.val * 8 + sq.file.val]!), .white, rights, none⟩

def perft (p : Position) : Nat → Nat
  | 0 => 1
  | 1 => (legalMoves p).length
  | n + 2 => (legalMoves p).foldl (fun acc m => acc + perft (applyMove p m) (n + 1)) 0

def checkPerft (name : String) (p : Position) (counts : List Nat) : IO Unit := do
  for (expected, depth) in counts.zipIdx 1 do
    let start ← IO.monoMsNow
    let leaves := perft p depth
    check (leaves == expected) s!"{name} depth {depth} expected {expected}, got {leaves}"
    IO.println s!"{name} depth {depth}  {leaves} leaves  {(← IO.monoMsNow) - start} ms"
    (← IO.getStdout).flush

def referenceCounts (deep : Bool) : IO Unit := do
  checkPerft "Start" initialPosition ([20, 400, 8902] ++ if deep then [197281, 4865609] else [])
  checkPerft "Kiwipete" (← fixture
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R" .all) [48, 2039, 97862]
  checkPerft "Position 3" (← fixture
    "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8" .none) [14, 191, 2812, 43238]
  checkPerft "Position 4" (← fixture
    "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1"
    ⟨false, false, true, true⟩) [6, 264, 9467]
  checkPerft "Position 5" (← fixture
    "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R" ⟨true, true, false, false⟩)
    [44, 1486, 62379]
  checkPerft "Position 6" (← fixture
    "r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1" .none)
    [46, 2079, 89890]

/-! ## Optional comparison with python-chess (checks/compare.py) -/

def squareName (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

def moveName (m : Move) : String :=
  squareName m.fromSq ++ squareName m.toSq ++
    match m.promotion with
    | none => ""
    | some .queen => "q"
    | some .rook => "r"
    | some .bishop => "b"
    | some .knight => "n"

def describe (s : GameState) : String :=
  let p := s.position
  let k := positionKey p
  let cr := k.castling
  let rights := (if cr.whiteKingSide then "K" else "") ++ (if cr.whiteQueenSide then "Q" else "") ++
    (if cr.blackKingSide then "k" else "") ++ (if cr.blackQueenSide then "q" else "")
  let ep := fun (sq : Option Square) => (sq.map squareName).getD "-"
  String.intercalate " " [if p.sideToMove == .white then "w" else "b",
    if rights.isEmpty then "-" else rights, ep p.enPassant, ep k.effectiveEnPassant,
    toString s.halfMoveClock, toString (repetitionCount s), toString (decide (CanClaimDrawNow s)),
    toString (decide (InCheck p.board p.sideToMove)), toString (decide (IsCheckmate p)),
    toString (decide (IsStalemate p))]

def compareGames : IO Unit := do
  let input ← IO.getStdin
  let mut state := initialState
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then
      state := initialState
      continue
    let [uci, layout, expected] := line.trimAscii.toString.splitOn "|" |
      throw (IO.userError "Expected move, layout and state")
    let some m := (legalMoves state.position).find? (fun m => moveName m == uci) |
      throw (IO.userError s!"Unexpected move {uci} at transition {count}")
    state := stepState state m
    let reference ← fixture layout .none
    check (state.position.board == reference.board && describe state == expected)
      s!"Mismatch at transition {count} after {uci}. Expected {layout} {expected}, got {describe state}"
    count := count + 1
  check (count > 0) "No game data"
  IO.println s!"Matched {count} transitions against python-chess."

/-! ## The fast generator: same counts, same moves, and timings -/

def fastPerft (p : Position) : Nat → Nat
  | 0 => 1
  | 1 => (fastLegalMoves p).length
  | n + 2 => (fastLegalMoves p).foldl (fun acc m => acc + fastPerft (applyMove p m) (n + 1)) 0

/-- Compare both generators at `p` and at every position within `depth` plies. -/
def agreesTo (p : Position) : Nat → Bool
  | 0 => Fast.agrees p
  | n + 1 => Fast.agrees p && (legalMoves p).all fun m => agreesTo (applyMove p m) n

def checkFastPerft (name : String) (p : Position) (counts : List Nat) : IO Unit := do
  check (agreesTo p 1) s!"{name}: the generators disagree within one ply"
  for (expected, depth) in counts.zipIdx 1 do
    let start ← IO.monoMsNow
    let leaves := fastPerft p depth
    check (leaves == expected) s!"{name} depth {depth} expected {expected}, got {leaves} (fast)"
    IO.println s!"{name} depth {depth}  {leaves} leaves  {(← IO.monoMsNow) - start} ms (fast)"
    (← IO.getStdout).flush

def fastReferenceCounts (deep : Bool) : IO Unit := do
  checkFastPerft "Start" initialPosition ([20, 400, 8902] ++ if deep then [197281, 4865609] else [])
  checkFastPerft "Kiwipete" (← fixture
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R" .all) [48, 2039, 97862]
  checkFastPerft "Position 3" (← fixture
    "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8" .none) [14, 191, 2812, 43238]
  checkFastPerft "Position 4" (← fixture
    "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1"
    ⟨false, false, true, true⟩) [6, 264, 9467]
  checkFastPerft "Position 5" (← fixture
    "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R" ⟨true, true, false, false⟩)
    [44, 1486, 62379]
  checkFastPerft "Position 6" (← fixture
    "r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1" .none)
    [46, 2079, 89890]

end PlanChecks

def main (args : List String) : IO Unit := do
  if args == ["--games"] then return ← PlanChecks.compareGames
  PlanChecks.check (args == [] || args == ["--deep"]) "Usage: lake exe planChecks [--deep|--games]"
  PlanChecks.checkQueen
  PlanChecks.checkBounds
  PlanChecks.checkRules
  PlanChecks.checkCorner
  PlanChecks.referenceCounts (args == ["--deep"])
  PlanChecks.fastReferenceCounts (args == ["--deep"])
