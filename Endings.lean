import SolveChess.Prune
import SolveChess.Duel
import SolveChess.TableIndex
import SolveChess.FastMoves

/-! Solve small endings and check the result.

The solver is not trusted. It enumerates a family of positions closed
under captures and promotions, then iterates the bound equations until
nothing changes. `Table.exactOkWith` then checks every entry. Its
soundness theorem is `Table.exact_ok`.
-/

open SolveChess SolveChess.Bounds

namespace Endings

def fail (message : String) : IO Unit := throw (IO.userError message)

instance : Inhabited Position := ⟨⟨Board.empty, .white, .none, none⟩⟩
instance : Inhabited Entry := ⟨⟨default, 0⟩⟩

def squareOf (i : Nat) : Square := ⟨⟨i % 8, Nat.mod_lt _ (by decide)⟩, ⟨i / 8 % 8, Nat.mod_lt _ (by decide)⟩⟩

/-- A board that reads from a flat array. -/
def boardOf (cells : Array (Option Piece)) : Board :=
  Board.mk fun sq => cells.getD (squareIndex sq) none

def letter (p : Piece) : Char :=
  let c := match p.kind with
    | .king => 'k' | .queen => 'q' | .rook => 'r' | .bishop => 'b' | .knight => 'n' | .pawn => 'p'
  if p.color == .white then c.toUpper else c

def parsePiece (ch : Char) : Option Piece :=
  let color := if ch.isUpper then Color.white else Color.black
  match ch.toLower with
  | 'q' => some ⟨color, .queen⟩ | 'r' => some ⟨color, .rook⟩ | 'b' => some ⟨color, .bishop⟩
  | 'n' => some ⟨color, .knight⟩ | 'p' => some ⟨color, .pawn⟩ | _ => none

/-- Piece placement and turn in FEN order, for reporting one position. -/
def fen (p : Position) : String := Id.run do
  let mut out := ""
  for r in [0:8] do
    let mut gap := 0
    for f in [0:8] do
      match p.board (squareOf ((7 - r) * 8 + f)) with
      | none => gap := gap + 1
      | some piece =>
        if gap > 0 then out := out ++ toString gap
        gap := 0
        out := out.push (letter piece)
    if gap > 0 then out := out ++ toString gap
    if r < 7 then out := out.push '/'
  let rights := effectiveCastling p
  let flags := String.ofList ((if rights.whiteKingSide then ['K'] else []) ++
    (if rights.whiteQueenSide then ['Q'] else []) ++ (if rights.blackKingSide then ['k'] else []) ++
    (if rights.blackQueenSide then ['q'] else []))
  return out ++ (if p.sideToMove == .white then " w " else " b ") ++
    (if flags.isEmpty then "-" else flags) ++ " -"

def rankOfPiece (p : Piece) : Nat :=
  (if p.color == .white then 0 else 6) + (match p.kind with
    | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5)

/-- A family is a multiset of pieces other than the two kings. -/
abbrev Material := List Piece

def normalize (m : Material) : Material :=
  (m.toArray.qsort fun a b => rankOfPiece a < rankOfPiece b).toList

def name (m : Material) : String :=
  "K" ++ String.ofList (m.filter (·.color == .white) |>.map (fun p => (letter p).toUpper)) ++
  "K" ++ String.ofList (m.filter (·.color == .black) |>.map (fun p => (letter p).toUpper))

def removeAt (m : Material) (i : Nat) : Material := m.take i ++ m.drop (i + 1)

/-- Material after one capture, one promotion, or both. -/
def children (m : Material) : List Material :=
  let captures := (List.range m.length).map (removeAt m)
  let promote (base : Material) : List Material :=
    (List.range base.length).flatMap fun i =>
      match base[i]? with
      | some piece =>
        if piece.kind != .pawn then [] else
        [PieceKind.queen, .rook, .bishop, .knight].map fun kind =>
          removeAt base i ++ [⟨piece.color, kind⟩]
      | none => []
  (captures ++ promote m ++ captures.flatMap promote).map normalize

partial def closure (todo : List Material) (seen : List Material) : List Material :=
  match todo with
  | [] => seen
  | m :: rest =>
    if seen.contains m then closure rest seen
    else closure (children m ++ rest) (seen ++ [m])

/-- Every way to put the pieces on empty squares from `first` on. A family
    is sorted, so identical pieces are neighbors in the list. The second of
    two identical pieces goes on a later square than the first. Otherwise
    swapping them would list the same board twice. -/
partial def place (pieces : List Piece) (cells : Array (Option Piece)) (first : Nat)
    (acc : Array (Array (Option Piece))) : Array (Array (Option Piece)) :=
  match pieces with
  | [] => acc.push cells
  | piece :: rest => Id.run do
    let mut acc := acc
    for i in [first:64] do
      let rank := i / 8
      if (cells.getD i none).isNone && !(piece.kind == .pawn && (rank == 0 || rank == 7)) then
        let next := if rest.head? == some piece then i + 1 else 0
        acc := place rest (cells.set! i (some piece)) next acc
    return acc

/-- Run a pure function over chunks on the task pool, which has one worker
    per core. A small input gets fewer chunks, so no task starts without work. -/
def parMap {α β : Type} (xs : Array α) (f : α → β) (limit : Nat := 48) : Array β :=
  let chunks := max 1 (min limit (xs.size / 256))
  let step := (xs.size + chunks - 1) / chunks
  let tasks := (List.range chunks).map fun i =>
    Task.spawn fun _ =>
      (xs.extract (i * step) (min xs.size ((i + 1) * step))).map f
  tasks.foldl (fun acc t => acc ++ t.get) #[]

/-- Every set of castling rights the board can hold. A right needs its
    king and rook on their home squares, as in `effectiveCastling`. -/
def rightsOn (board : Board) : List CastlingRights :=
  let most := effectiveCastling ⟨board, .white, .all, none⟩
  let choices (held : Bool) : List Bool := if held then [false, true] else [false]
  (choices most.whiteKingSide).flatMap fun wk =>
    (choices most.whiteQueenSide).flatMap fun wq =>
      (choices most.blackKingSide).flatMap fun bk =>
        (choices most.blackQueenSide).map fun bq => ⟨wk, wq, bk, bq⟩

/-- Both turns of every placement in which the side that just moved is
    not in check, with every set of castling rights the board can hold.
    The check test also removes adjacent kings. No en passant target is
    listed. A capture en passant needs a pawn of each color, and `solveFor`
    stops if any move leaves the listed positions. -/
def turns (boards : Array (Array (Option Piece))) : Array Position :=
  let both := parMap boards fun cells =>
    let board := boardOf cells
    [Color.white, Color.black].flatMap fun turn =>
      if Fast.fastInCheck board turn.opponent then []
      else (rightsOn board).map fun rights => (⟨board, turn, rights, none⟩ : Position)
  both.foldl (fun acc ps => acc ++ ps.toArray) #[]

def positions (m : Material) : Array Position :=
  turns (place (⟨.white, .king⟩ :: ⟨.black, .king⟩ :: m) (Array.replicate 64 none) 0 #[])

/-- For the d-file duel the pawns start on d2 and d7. While both
    remain, neither has anything it can capture and they cannot pass.
    Zero denotes a captured pawn. After a capture the survivor can
    promote, so include every resulting three-piece family separately.
    The move graph is checked for missing destinations in solveFor. -/
def duelPawns : Array Position := Id.run do
  let mut boards := #[]
  for w in [0:7] do
    for b in [0:7] do
      if (w == 0 && b == 0) || (w != 0 && b != 0 && b ≤ w) then continue
      let mut cells : Array (Option Piece) := Array.replicate 64 none
      if w != 0 then cells := cells.set! (8 * w + 3) (some ⟨.white, .pawn⟩)
      if b != 0 then cells := cells.set! (8 * b + 3) (some ⟨.black, .pawn⟩)
      boards := place [⟨.white, .king⟩, ⟨.black, .king⟩] cells 0 boards
  return turns boards

/-- What the solver keeps for one position. Successors store twice the row
    number, plus one for a capture or pawn move. -/
structure Node where
  fixed : Option Nat
  own : Bool
  next : Array Nat
  deriving Inhabited

def missing : Nat := 1 <<< 40

def node (c : Color) (index : PositionKey → Option Nat) (p : Position) : Node :=
  let moves := fastLegalMoves p
  if moves.isEmpty then
    let mate := decide (InCheck p.board p.sideToMove ∧ p.sideToMove.opponent = c)
    ⟨some (if mate then 150 else 0), false, #[]⟩
  else if OnlyNonAdjacentKings p.board then ⟨some 0, false, #[]⟩
  else
    let next := moves.toArray.map fun m =>
      let row := (index (positionKey (applyMove p m))).getD missing
      2 * row + (if resetsHalfMoveClock p m then 1 else 0)
    ⟨none, decide (p.sideToMove = c), next⟩

/-- The clocks at which one move keeps the win, as a count from zero. -/
def gain (nodes : Array Node) (values : Array Nat) (code : Nat) : Nat :=
  let row := code / 2
  if row ≥ nodes.size then 0
  else
    let n := values[row]!
    let mate := n == 150 && (nodes[row]!).fixed.isSome
    if mate then 1000
    else if code % 2 == 1 then (if n ≥ 1 then 1000 else 0)
    else min 99 (n - 1)

partial def iterate (nodes : Array Node) (values : Array Nat) (sweeps : Nat) : Array Nat × Nat :=
  let (values, changed) := Id.run do
    let mut values := values
    let mut changed := false
    for i in [0:nodes.size] do
      let nd := nodes[i]!
      if nd.fixed.isNone then
        let gains := nd.next.map (gain nodes values)
        let n := if nd.own then min 150 (gains.foldl max 0) else min 100 (gains.foldl min 1000)
        if n != values[i]! then
          values := values.set! i n
          changed := true
    return (values, changed)
  if changed then iterate nodes values (sweeps + 1) else (values, sweeps + 1)

/-- Store the board as data again. Each move otherwise adds a layer to
    every later lookup. -/
def repack (s : GameState) : GameState :=
  { s with position := { s.position with board := s.position.board.pack } }

/-- Follow the table from the last winning clock against the reply that
    leaves the smallest bound. Return the plies played to mate. -/
partial def play (c : Color) (t : Table) (s : GameState) (plies : Nat) : Option Nat :=
  if IsCheckmate s.position then (if s.position.sideToMove = c then none else some plies)
  else if plies > 300 || s.halfMoveClock ≥ 100 then none
  else if s.position.sideToMove = c then
    match attack noKeys c t.lower s with
    | .move m => if IsLegalMove s.position m then play c t (repack (stepState s m)) (plies + 1) else none
    | _ => none
  else
    match legalMoves s.position with
    | [] => none
    | first :: rest =>
      let best := rest.foldl (fun a m =>
        if t.lower (applyMove s.position m) < t.lower (applyMove s.position a) then m else a) first
      if CanClaimDrawAfter s best then none else play c t (repack (stepState s best)) (plies + 1)

/-- Read the placement and turn fields of a FEN, such as `4k3/8/8/8/8/8/3P4/4K3 w`.
    Anything else is an error. The start has no castling rights and no
    en passant target, so later fields may only be `-` or move numbers. -/
def parseStart (text : String) : Except String Position := do
  let bad (why : String) : Except String Position := .error s!"Cannot read the start \"{text}\": {why}"
  match (text.splitOn " ").filter (· != "") with
  | rows :: turn :: rest =>
    unless turn == "w" || turn == "b" do return ← bad s!"the turn must be w or b, not {turn}"
    unless rest.all fun field => field == "-" || field.all Char.isDigit do
      return ← bad "castling rights and en passant targets are not supported"
    let ranks := rows.splitOn "/"
    unless ranks.length == 8 do return ← bad s!"expected 8 ranks, found {ranks.length}"
    let mut cells : Array (Option Piece) := Array.replicate 64 none
    for (row, r) in ranks.zipIdx do
      let mut file := 0
      for ch in row.toList do
        if ch.isDigit then
          let empty := ch.toNat - '0'.toNat
          unless 1 ≤ empty && empty ≤ 8 do return ← bad s!"{ch} cannot count empty squares"
          file := file + empty
        else
          let piece : Option Piece :=
            if ch.toLower == 'k' then some ⟨if ch.isUpper then .white else .black, .king⟩
            else parsePiece ch
          unless piece.isSome do return ← bad s!"unknown piece {ch}"
          unless file < 8 do return ← bad s!"rank {8 - r} is too long"
          cells := cells.set! ((7 - r) * 8 + file) piece
          file := file + 1
      unless file == 8 do return ← bad s!"rank {8 - r} covers {file} files"
    let count (piece : Piece) := (cells.filter (· == some piece)).size
    unless count ⟨.white, .king⟩ == 1 && count ⟨.black, .king⟩ == 1 do
      return ← bad "each side needs exactly one king"
    let pawnOnEdge := (List.range 8).any fun f =>
      [f, 56 + f].any fun i => (cells.getD i none).any (·.kind == .pawn)
    if pawnOnEdge then return ← bad "a pawn stands on the first or last rank"
    return ⟨boardOf cells, if turn == "w" then .white else .black, .none, none⟩
  | _ => bad "expected a placement and a turn"

/-- Only kings, or kings and one bishop or knight. No series of legal
    moves reaches mate from such a board, so the game has ended. -/
def kingsAndMinor (board : Board) : Bool :=
  let others := Square.all.filterMap fun sq =>
    (board sq).bind fun piece => if piece.kind == .king then none else some piece.kind
  match others with
  | [] => true
  | [kind] => kind == .bishop || kind == .knight
  | _ => false

/-- Rows reachable from one row by repeatedly expanding. -/
def reach (size : Nat) (expand : Nat → Array Nat) (start : Nat) : Array Nat := Id.run do
  let mut seen := Array.replicate size false
  let mut stack := #[start]
  let mut out := #[]
  seen := seen.set! start true
  while !stack.isEmpty do
    let i := stack.back!
    stack := stack.pop
    out := out.push i
    for j in expand i do
      if j < size && !seen[j]! then
        seen := seen.set! j true
        stack := stack.push j
  return out

def solveFor (c : Color) (label : String) (all : Array Position) (starts : List Position)
    (printRows : Bool) (useRules : Bool := false) :
    IO Unit := do
  let start ← IO.monoMsNow
  let rows := Bounds.hashIndex (all.map fun p => ⟨p, 0⟩)
  -- The solver's index trusts the hash. Two positions with one key, or two
  -- keys with one hash, would share a row and leave fewer rows than positions.
  unless rows.size == all.size do
    fail s!"{label}: {all.size - rows.size} of {all.size} positions share a key or a hash with an earlier one"
  let index := fun key => rows.get? (keyHash key)
  let nodes := parMap all (node c index)
  let lost := nodes.foldl (fun n nd => n + (nd.next.filter (· / 2 ≥ all.size)).size) 0
  unless lost == 0 do fail s!"{label}: {lost} moves leave the family"
  let built ← IO.monoMsNow
  let (values, sweeps) := iterate nodes (nodes.map fun nd => nd.fixed.getD 0) 0
  let solved ← IO.monoMsNow
  let entries := (all.zip values).map fun (p, n) => (⟨p, n⟩ : Entry)
  -- Entries keep the order of all. Use its index for the second pass
  -- too. The checker still compares the entire key on every lookup.
  let table : Table := ⟨entries, index⟩
  -- Each entry must be found through the index with its own number, and pass.
  let verdicts := parMap entries fun e => table.exactEntryOk c e (fastLegalMoves e.position)
  let bad := (verdicts.filter (!·)).size
  let checked ← IO.monoMsNow
  unless bad == 0 do fail s!"{label}: the checker rejected {bad} of {entries.size} entries"
  -- A corrupted copy must be rejected. Raise the first positive bound below 99 by one.
  -- The changed entry itself should fail. Scan the whole copy only if it does not.
  match entries.findIdx? (fun e => 0 < e.bound && e.bound < 99) with
  | none => pure ()
  | some i =>
    let changed := entries.modify i fun e => { e with bound := e.bound + 1 }
    let wrong : Table := { table with entries := changed }
    -- The index must show the changed entry, so that the numbers are what fails.
    unless (changed[i]?.map wrong.shows).getD false do
      fail s!"{label}: the index hides the corrupted entry"
    let here := entries[i]!.position
    let caught := !wrong.exactOkWith c here (fastLegalMoves here) || (parMap changed fun e =>
      !wrong.exactOkWith c e.position (fastLegalMoves e.position)).any id
    unless caught do fail s!"{label}: a bound one too high was accepted"
  -- An index that hides its entries must be rejected as well. A few entries
  -- suffice, because the test does not depend on the position.
  let blind : Table := ⟨entries, fun _ => none⟩
  if (entries.extract 0 64).any fun e => blind.exactEntryOk c e (fastLegalMoves e.position) then
    fail s!"{label}: an entry hidden by its index was accepted"
  let won (own : Bool) := (entries.filter fun e =>
    0 < e.bound && decide (e.position.sideToMove = c) == own).size
  let mates := (nodes.filter fun nd => nd.fixed == some 150).size
  let slowest := entries.foldl (fun least e =>
    if e.position.sideToMove = c ∧ 0 < e.bound ∧ e.bound < least then e.bound else least) 150
  let longest := entries.find? fun e => e.position.sideToMove = c ∧ e.bound == slowest
  -- Play a sample of wins from their last winning clock.
  let sample := (entries.zipIdx.filter fun (e, i) =>
    i % 4999 == 0 && 0 < e.bound && e.bound ≤ 100).map (·.1)
  let games := parMap sample fun e =>
    (play c table ⟨e.position, e.bound - 1, [positionKey e.position]⟩ 0).isSome
  unless games.all id do fail s!"{label}: the table strategy failed to mate in a sampled game"
  let played ← IO.monoMsNow
  let side := if c == .white then "White" else "Black"
  IO.println s!"{label} {side}: {entries.size} entries, {won true} wins to move, {won false} wins with the defender to move, {mates} mates, least positive bound to move {slowest}, {sweeps} sweeps"
  IO.println s!"{label} {side}: graph {built - start} ms, solve {solved - built} ms, check {checked - solved} ms ({entries.size * 1000 / (max 1 (checked - solved))} entries/s), {sample.size} games {played - checked} ms"
  match longest with
  | some e => if slowest < 150 then
      IO.println s!"{label} {side}: one position with bound {slowest} is {fen e.position}"
  | none => pure ()
  -- For each start, count what play can reach and what a certificate needs.
  for s in starts do
    match index (positionKey s) with
    | none => IO.println s!"{label} {side}: the start {fen s} is outside this family"
    | some row =>
      let bound := values[row]!
      -- Every edge of the position graph the solver uses.
      let graph := reach all.size (fun i => (nodes[i]!).next.map (· / 2)) row
      -- The same walk, stopping where the game has ended on the board:
      -- mate, stalemate, or too little material to mate.
      let everything := reach all.size (fun i =>
        if kingsAndMinor (all[i]!).board then #[] else (nodes[i]!).next.map (· / 2)) row
      let attacking := bound > 0
      -- Stop when the attacker has only a king, or the entire board
      -- has at most one minor beside the kings. Retain the requested
      -- start even if a proved material rule covers it.
      let handoff := fun i => useRules && !attacking && i != row &&
        materialBound c (all[i]!) == 0
      -- The side holding the certificate plays one move. The other side plays all.
      -- `choose` and `reply` take the first accepted move in the order of the
      -- reference `legalMoves`, whichever generator built the graph. The two
      -- generators order moves differently and `C` depends on this tie-break,
      -- so a change here changes what the measurement means.
      let chosen := fun i =>
        let nd := nodes[i]!
        let p := all[i]!
        let n := values[i]!
        if nd.fixed.isSome || handoff i then #[]
        -- A defense can drift upward by one per quiet move. `UpperOK` accepts 150
        -- anywhere, and 100 where the defender is to move and can claim. No move
        -- is needed there, and `reply` may have none to offer.
        else if !attacking && (n ≥ 150 || (!nd.own && n ≥ 100)) then #[]
        else if nd.own == attacking then
          let m := if attacking then choose p fun m => decide (Keeps noKeys c table.lower p m)
            else reply noKeys c table.upper p
          #[(index (positionKey (applyMove p m))).getD missing]
        -- From 99 on, a quiet move by the attacker is stopped by the clock, so
        -- only captures and pawn moves need their destination in the table.
        else if !attacking && n ≥ 99 then (nd.next.filter (· % 2 == 1)).map (· / 2)
        else nd.next.map (· / 2)
      let rows := (reach all.size chosen row).filter (fun i => !handoff i)
      let part := Table.hashed (rows.map fun i => entries[i]!)
      let hi := if useRules then part.upperWith (materialBound c) else part.upper
      -- Each row must be visible in the smaller table and pass there.
      let good := (parMap part.entries fun e =>
        part.shows e && (if attacking then decide (LowerOK noKeys c part.lower e.position)
        else decide (UpperOK noKeys c hi e.position))).all id
      unless good do fail s!"{label} {side}: the certificate from {fen s} was rejected"
      -- The certificate must hold the start itself, with the solved bound.
      unless part.find? s == some bound && (attacking || (hi s == bound && !decide (Frozen.Mate c s))) do
        fail s!"{label} {side}: the certificate from {fen s} does not hold its start"
      let combined := useRules && !attacking
      if printRows then
        for e in part.entries do
          let tag := if combined then "row+rules" else "row"
          IO.println s!"{tag}\t{side}\t{fen s}\t{fen e.position}\t{e.bound}"
      -- With one reachable key the logarithm is zero and the ratio has no value.
      let ratio := if everything.size ≤ 1 then "undefined"
        else toString (Float.log rows.size.toFloat / Float.log everything.size.toFloat)
      let kind := if attacking then s!"win below clock {bound}"
        else if combined then "no win at any clock (with material rules)" else "no win at any clock"
      IO.println s!"{label} {side}: from {fen s}, {kind}. Keys reachable before the game ends on the board N = {everything.size}, an upper bound that ignores clocks and repetition ({graph.size} in the solver's graph). Checked certificate C = {rows.size} entries, taking the first accepted move in the order of legalMoves. log C / log N = {ratio}"

def duelStart : String := "4k3/3p4/8/8/8/8/3P4/4K3 w"

/-- Reread just the two small defenses, without constructing the family
    or trusting its hash map, move graph, labels or reported result. -/
def replayDuel (file : String) (shrink : Bool := false) : IO Unit := do
  let .ok root := parseStart duelStart | throw (IO.userError "Invalid duel start")
  let mut white := #[]
  let mut black := #[]
  let input ← IO.FS.readFile file
  for line in (input.replace "\r" "").splitOn "\n" do
    unless line.startsWith "row" do continue
    let ["row+rules", side, start, pos, bound] := line.splitOn "\t" |
      throw (IO.userError "Expected rows exported by endings duel --rows")
    unless start == fen root do fail "Unexpected target in duel certificate"
    let .ok p := parseStart pos | throw (IO.userError "Invalid row position")
    unless fen p == pos do fail "Noncanonical row position"
    let some n := bound.toNat? | throw (IO.userError "Invalid row bound")
    let e : Entry := ⟨p, n⟩
    match side with
    | "White" => white := white.push e
    | "Black" => black := black.push e
    | _ => fail "Invalid attacker"
  let w := Table.hashed white
  let b := Table.hashed black
  let s : GameState := ⟨root, 0, [positionKey root]⟩
  if shrink then
    unless w.holds .white root && b.holds .black root do fail "Input defenses failed"
  let w := if shrink then Prune.smaller .white root w 8 else w
  let b := if shrink then Prune.smaller .black root b 8 else b
  if hw : w.holds .white s.position then
    if hb : b.holds .black s.position then
      let .draw wf _ bf _ := Table.materialDraw s w b hw hb | fail "Expected two defenses"
      let .move m := wf s | fail "Expected a White move"
      unless decide (IsLegalMove root m) do fail "Invalid first move"
      let t := stepState s m
      let .move n := bf t | fail "Expected a Black reply"
      unless decide (IsLegalMove t.position n) do fail "Invalid reply"
      IO.println s!"Compiled draw check passed for {fen root}. Against White: {w.entries.size} rows. Against Black: {b.entries.size} rows."
      IO.println s!"After White plays: {fen t.position}. After Black replies: {fen (stepState t n).position}."
      if shrink then
        for (side, part) in [("White", w), ("Black", b)] do
          for e in part.entries do
            IO.println s!"row+rules\t{side}\t{fen root}\t{fen e.position}\t{e.bound}"
    else fail "White's defense against Black failed"
  else fail "Black's defense against White failed"

/-- Check the compact data from the repository without solving the
    ending or loading any external table. -/
def checkBands (printRows : Bool) : IO Unit := do
  unless fen Duel.start == duelStart ++ " - -" do fail "Wrong duel start"
  let some (.draw wf _ bf _) := Duel.solution? | fail "Band check failed"
  let .move m := wf Duel.initial | fail "Expected a first move"
  unless decide (IsLegalMove Duel.start m) do fail "Illegal first move"
  let t := stepState Duel.initial m
  let .move n := bf t | fail "Expected a reply"
  unless decide (IsLegalMove t.position n) do fail "Illegal reply"
  for (side, gs) in [("White", Duel.againstWhite), ("Black", Duel.againstBlack)] do
    let mut count := 0
    for g in gs do
      for w in Square.all do
        for b in Square.all do
          if g.marked w b then
            count := count + 1
            if printRows then
              IO.println s!"row+rules\t{side}\t{fen Duel.start}\t{fen (g.position w b)}\t0"
    IO.println s!"Compiled band check against {side}: {count} marked positions"

def duel (starts : List Position) (printRows useRules : Bool) : IO Unit := do
  let .ok root := parseStart duelStart | throw (IO.userError "Invalid duel start")
  let starts := if starts.isEmpty then [root] else starts
  let extras := [Color.white, Color.black].flatMap fun c =>
    [PieceKind.queen, .rook, .bishop, .knight].map fun kind => [Piece.mk c kind]
  let pawns := duelPawns
  let all := ([] :: extras).foldl (fun acc m => acc ++ positions m) pawns
  IO.println s!"Duel: {pawns.size} pawn positions, {all.size} including promotions and bare kings"
  for c in [Color.white, Color.black] do
    solveFor c "Duel" all starts printRows useRules

def run (spec : String) (starts : List Position) (printRows : Bool) : IO Unit := do
  if spec == "duel" || spec == "duel-full" then return ← duel starts printRows (spec == "duel")
  unless spec.toList.all fun ch => (parsePiece ch).isSome do
    fail s!"Cannot read the pieces \"{spec}\". Use Q, R, B, N or P, in lower case for Black."
  let material := normalize (spec.toList.filterMap parsePiece)
  let families := closure [material] []
  let all := families.foldl (fun acc m => acc ++ positions m) #[]
  let label := name material
  IO.println s!"{label}: {all.size} positions in {families.map name}"
  for c in [Color.white, Color.black] do
    if all.all fun p => decide (OnlyKing c p.board) then
      IO.println s!"{label} {if c == .white then "White" else "Black"}: only a king throughout, so the lone-king rule gives bound zero"
    else solveFor c label all starts printRows

end Endings

def main (args : List String) : IO Unit := do
  if args == ["check-duel"] then return ← Endings.checkBands false
  if args == ["check-duel", "--rows"] then return ← Endings.checkBands true
  if let ["verify-duel", file] := args then return ← Endings.replayDuel file
  if let ["shrink-duel", file] := args then return ← Endings.replayDuel file true
  if args.isEmpty then
    Endings.fail "Usage: lake exe endings Q [R ...] [--rows] or lake exe endings duel [--rows]. Upper case is White, lower case Black."
  let rec split : List String → Except String (List String × List Position)
    | ["--start"] => .error "--start needs a placement and a turn, such as \"4k3/8/8/8/8/8/3P4/4K3 w\""
    | "--start" :: text :: rest => do
      let start ← Endings.parseStart text
      let (specs, starts) ← split rest
      return (specs, start :: starts)
    | spec :: rest => do
      let (specs, starts) ← split rest
      return (spec :: specs, starts)
    | [] => .ok ([], [])
  -- Read every start before solving, so a malformed one stops the run.
  let printRows := args.contains "--rows"
  match split (args.filter (· != "--rows")) with
  | .error message => Endings.fail message
  | .ok (specs, starts) =>
    if specs.isEmpty then
      Endings.fail "Name at least one family, such as P, before or after the starts."
    for spec in specs do
      Endings.run spec starts printRows
