import SolveChess.Prune
import SolveChess.Duel
import SolveChess.TableIndex
import SolveChess.FastMoves
import SolveChess.Replay

/-! Solve small endings and check the result.

The solver is not trusted. It enumerates a family of positions closed
under captures and promotions, then iterates the bound equations until
nothing changes. `Table.exactOkWith` then checks every entry. Its
soundness theorem is `Table.exact_ok`.

A family is named by its pieces, as in `lake exe endings P`, or by a
start, as in `lake exe endings --from "4k3/3p4/8/8/8/8/3P4/4K3 w"`. The
second form lists the positions play can reach from the start. With
`--win-for white` it searches for one side's win alone, and with
`--hold-for black` for one side's defense alone. Either needs far fewer
positions and proves nothing if it does not find what it looks for. Add
`--lazy` to a search for a defense and it lists only the positions its
proof needs.

For each start the run extracts the certificate a strategy needs and
checks it as a table of its own. `--export DIR` writes that certificate
as Lean modules, in the format of `SolveChess.Replay`, for the kernel to
check.
-/

open SolveChess SolveChess.Bounds

namespace Endings

def fail (message : String) : IO Unit := throw (IO.userError message)

/-- Print a line and flush it, so that a run that dies keeps its progress. -/
def report (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- A count with its noun, such as `1 entry` or `183 entries`. -/
def plural (n : Nat) (one many : String) : String := s!"{n} {if n == 1 then one else many}"

instance : Inhabited Position := ⟨⟨Board.empty, .white, .none, none⟩⟩
instance : Inhabited Entry := ⟨⟨default, 0⟩⟩
instance : Inhabited Replay.Tree := ⟨.leaf⟩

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

/-- A second hash with other constants. Two keys that share both hashes
    are taken to be equal while listing positions. The table check does not
    rely on this, because `Table.find?` compares the keys themselves. -/
def keyHash2 (k : PositionKey) : UInt64 :=
  let board := Square.all.foldl
    (fun h sq => mix (h + 0x9e3779b97f4a7c15) (pieceCode (k.board sq) + 17)) 0x2545f4914f6cdd1d
  mix (mix board (keyHash k >>> 7)) (if k.sideToMove == .white then 3 else 5)

/-- Rows of a certificate from `start`, walked depth first. Where the holder
    picks, `options` lists the rows of its accepted moves. Elsewhere it lists
    the rows that must all be covered. A `free` row is covered by a rule and
    needs no entry. The holder prefers a free row, then a row already listed,
    then the lowest score. -/
def pickRows (size : Nat) (picks : Nat → Bool) (options : Nat → Array Nat) (free : Array Bool)
    (score : Array Nat) (start : Nat) : Array Nat := Id.run do
  if free[start]! then return #[]
  let mut seen := Array.replicate size false
  let mut stack := #[start]
  let mut out := #[]
  seen := seen.set! start true
  while !stack.isEmpty do
    let i := stack.back!
    stack := stack.pop
    out := out.push i
    let opts := (options i).filter (· < size)
    let next :=
      if picks i then
        match opts[0]? with
        | none => #[]
        | some first =>
          let rank := fun j => if free[j]! then 0 else if seen[j]! then 1 else 2
          #[opts.foldl (fun a j =>
            if rank j < rank a || (rank j == rank a && score[j]! < score[a]!) then j else a) first]
      else opts
    for j in next do
      if !free[j]! && !seen[j]! then
        seen := seen.set! j true
        stack := stack.push j
  return out

/-- A rough count of the entries a certificate needs below each row, a few
    plies deep. It ignores rows that two lines share. -/
def scores (size : Nat) (picks : Nat → Bool) (options : Nat → Array Nat) (free : Array Bool)
    (rounds : Nat) : Array Nat := Id.run do
  let mut score := free.map fun f => if f then 0 else 1
  for _ in [0:rounds] do
    let old := score
    score := (Array.range size).map fun i =>
      if free[i]! then 0
      else
        let opts := (options i).filter (· < size)
        let below :=
          if picks i then
            match opts[0]? with
            | none => 0
            | some first => opts.foldl (fun a j => min a old[j]!) old[first]!
          else opts.foldl (fun a j => a + old[j]!) 0
        min (1 <<< 40) (1 + below)
  return score

/-- A balanced search tree over the sorted entries from `low` up to `high`,
    written as Lean source. -/
partial def treeTerm (rows : Array (Nat × Nat)) (low high : Nat) : String :=
  if low ≥ high then ".leaf"
  else
    let mid := (low + high) / 2
    let (k, v) := rows[mid]!
    s!"(.node {treeTerm rows low mid} {k} {v} {treeTerm rows (mid + 1) high})"

/-- The same tree as data, to test the entry checks in compiled code. -/
partial def treeOf (rows : Array (Nat × Nat)) (low high : Nat) : Replay.Tree :=
  if low ≥ high then .leaf
  else
    let mid := (low + high) / 2
    let (k, v) := rows[mid]!
    .node (treeOf rows low mid) k v (treeOf rows (mid + 1) high)

/-- The ranges checked by separate theorems, the entries above them, and
    the definitions and theorems that join them, lowest first. Each join
    carries the number of the block that holds it, or none above the
    blocks. -/
structure Pieces where
  chunks : Array (Nat × Nat) := #[]
  tops : Array (Nat × Nat) := #[]
  joins : Array (Option Nat × String) := #[]
  proofs : Array (Option Nat × String) := #[]

/-- Split the top of the tree. Each range becomes a named subtree `s`
    with its own theorem `c`. Each entry above the ranges gets a node `t`
    of its own and a theorem `a` that joins the two theorems below it.
    Returns the name of this part and of its theorem. One definition for
    the whole top was 1.5 MB for 90,403 entries, and Lean did not finish
    elaborating it. A join over at most `block` ranges belongs to the
    block of its first range. -/
partial def splitTop (rows : Array (Nat × Nat)) (block low high depth : Nat) :
    StateM Pieces (String × String) := do
  if low ≥ high then return (".leaf", "rfl")
  if depth == 0 then
    let j := (← get).chunks.size
    modify fun s => { s with chunks := s.chunks.push (low, high) }
    return (s!"s{j}", s!"c{j}")
  let first := (← get).chunks.size
  let mid := (low + high) / 2
  let (leftTerm, leftProof) ← splitTop rows block low mid (depth - 1)
  let i := (← get).tops.size
  let (k, v) := rows[mid]!
  modify fun s => { s with tops := s.tops.push (k, v) }
  let (rightTerm, rightProof) ← splitTop rows block (mid + 1) high (depth - 1)
  let home := if 2 ^ depth ≤ block then some (first / block) else none
  modify fun s => { s with
    joins := s.joins.push (home, s!"def t{i} : Tree := .node {leftTerm} {k} {v} {rightTerm}\n")
    proofs := s.proofs.push
      (home, s!"theorem a{i} : t{i}.all entry = true := Tree.all_node {leftProof} e{i} {rightProof}\n") }
  return (s!"t{i}", s!"a{i}")

/-- The words every generated module carries. An export changes only
    files that hold them. -/
def generatedMark : String := "Generated by `lake exe endings`. Do not edit."

/-- Where an export goes: the parts of the folder's path below the package
    root, which are also the parts of the module name. -/
structure Target where
  parts : List String

/-- The folder as a path. -/
def Target.folder (target : Target) : System.FilePath := System.mkFilePath target.parts

/-- The folder as it is printed, the same on every system. -/
def Target.name (target : Target) : String := "/".intercalate target.parts

/-- Read the folder given to `--export`. The module name comes from the
    folder's path below the package root, so `./Certs/TwoPawn` and
    `Certs\TwoPawn\` both mean `Certs.TwoPawn`. A path that leaves the root
    is refused, and so is a part that cannot be part of a module name. -/
def parseTarget (dir : String) : Except String Target := do
  if dir.startsWith "/" || dir.startsWith "\\" || dir.any (· == ':') then
    throw s!"--export needs a folder below the package root, such as Certs/TwoPawn, not {dir}"
  let parts := ((dir.replace "\\" "/").splitOn "/").filter fun part => part != "" && part != "."
  if parts.isEmpty then throw "--export needs a folder, such as Certs/TwoPawn"
  for part in parts do
    if part == ".." then
      throw s!"--export needs a folder below the package root, such as Certs/TwoPawn, not {dir}"
    let letter := fun (ch : Char) => ch.isAlpha || ch == '_'
    let fine := match part.toList with
      | [] => false
      | first :: rest => letter first && rest.all fun ch => letter ch || ch.isDigit
    unless fine do
      throw s!"--export cannot name a Lean module after \"{part}\" in {dir}. Use letters, digits and underscores, with no digit first."
  return ⟨parts⟩

/-- A name this exporter gives a module inside a side's folder. -/
def ownName (name : String) : Bool :=
  name == "Data.lean" || ['C', 'D', 'P'].any fun letter =>
    match name.toList with
    | first :: rest =>
      let digits := rest.take (rest.length - 5)
      first == letter && name.endsWith ".lean" && !digits.isEmpty && digits.all Char.isDigit
    | [] => false

/-- The generated modules an earlier export left for one side. It fails,
    before anything is changed, if the side's module or its folder holds
    anything this tool did not write. -/
def claim (target : Target) (side : String) : IO (Array System.FilePath) := do
  let top := target.folder / s!"{side}.lean"
  let folder := target.folder / side
  let marked : System.FilePath → IO Bool := fun path => do
    try return decide (((← IO.FS.readFile path).splitOn generatedMark).length > 1)
    catch _ => return false
  let refuse : System.FilePath → String → IO Unit := fun path why =>
    fail s!"{path} {why}. --export changes only modules that an earlier export wrote, so nothing under {target.name} was changed."
  if ← top.pathExists then
    if ← top.isDir then refuse top "is a folder"
    unless ← marked top do refuse top "was not written by this tool"
  let mut found := #[]
  if ← folder.pathExists then
    unless ← folder.isDir do refuse folder "is not a folder"
    for entry in ← folder.readDir do
      if ← entry.path.isDir then refuse entry.path "is a folder"
      unless ownName entry.fileName do refuse entry.path "is not a module of an export"
      unless ← marked entry.path do refuse entry.path "was not written by this tool"
      found := found.push entry.path
  return found

/-- Remove an earlier export for a side that needs no table from this
    start, so that nothing stale is left to build. -/
def dropExport (target : Target) (side : String) : IO Unit := do
  let old ← claim target side
  let top := target.folder / s!"{side}.lean"
  let had ← top.pathExists
  for path in old do IO.FS.removeFile path
  if had then IO.FS.removeFile top
  if had || !old.isEmpty then
    IO.println s!"{target.name}: removed an earlier export for {side}, which this start does not need"

/-- A search that was asked to export and found nothing to write fails,
    so that a script cannot go on to build an earlier export. -/
def noExport (out : Option Target) (label : String) : IO Unit := do
  if let some target := out then
    fail s!"{label}: no certificate was found, so --export wrote nothing. The files under {target.name} are unchanged."

/-- Write a certificate as Lean modules under the target, for the kernel to
    replay. The `D` modules hold the tree in blocks and `Data` joins them.
    Each `C` module checks a share of the entries. The `P` modules and the
    module named after the side join the theorems into `ok`. The entry
    checks first run here in compiled code, so a certificate the kernel
    would reject is never written.

    No module holds more than a few thousand declarations. With 16,384
    definitions in one module Lean reported a deep recursion from about
    the 11,700th on. The data modules also turn off the extraction of
    closed terms, which took time quadratic in the number of entries.

    Each theorem covers about eight entries. The kernel's time per entry
    grows with the entries one theorem covers. On the corner draw it was
    0.19 s for 10 entries, 0.37 s for 40 and 1.56 s for 103.

    Only modules of an earlier export are replaced or removed. `claim`
    stops the export before it changes anything if the folder holds any
    other file. -/
def exportCert (target : Target) (c : Color) (attacking : Bool) (what : String)
    (entries : Array Entry) : IO Unit := do
  let dir := target.name
  let side := if c == .white then "White" else "Black"
  let rows := (entries.map fun e => (Replay.code e.position, e.bound)).qsort fun a b => a.1 < b.1
  for i in [1:rows.size] do
    unless rows[i - 1]!.1 < rows[i]!.1 do fail s!"{dir}: two entries share the code {rows[i]!.1}"
  let tree := treeOf rows 0 rows.size
  let colorTerm := if c == .white then ".white" else ".black"
  let test := if attacking then s!"Tree.lowerEntry {colorTerm} root"
    else s!"Tree.upperEntry {colorTerm} (loneKing {colorTerm}) root"
  let passes := (parMap rows fun (k, v) =>
    if attacking then Replay.Tree.lowerEntry c tree k v
    else Replay.Tree.upperEntry c (loneKing c) tree k v).all id
  unless passes do fail s!"{dir}: the replay checks reject the certificate for {side}"
  let mut depth := 0
  while rows.size / (2 ^ depth) > 8 do depth := depth + 1
  -- A block is a subtree over at most 1,024 ranges.
  let block := 2 ^ min depth 10
  let ((rootTerm, proof), pieces) := (splitTop rows block 0 rows.size depth).run {}
  let blocks := (pieces.chunks.size + block - 1) / block
  let mod := ".".intercalate (target.parts ++ [side])
  let folder := target.folder / side
  -- Every module is put together first and written at the end.
  let mut written : Array (System.FilePath × String) := #[]
  let header := s!"namespace {mod}\nopen SolveChess SolveChess.Bounds SolveChess.Replay\n\n"
  let generated := s!"/-! {generatedMark} -/\n\n"
  let within := fun (b : Nat) (texts : Array (Option Nat × String)) =>
    "".intercalate ((texts.filter fun t => t.1 == some b).map (·.2)).toList
  for b in [0:blocks] do
    let mut text := "import SolveChess.Replay\n\n" ++ generated ++ header ++
      "set_option compiler.extract_closed false\n\n"
    for j in [b * block : min pieces.chunks.size ((b + 1) * block)] do
      let range := pieces.chunks[j]!
      text := text ++ s!"def s{j} : Tree := {treeTerm rows range.1 range.2}\n"
    written := written.push (folder / s!"D{b}.lean", text ++ "\n" ++ within b pieces.joins ++ s!"\nend {mod}\n")
  let above := fun (texts : Array (Option Nat × String)) =>
    "".intercalate ((texts.filter fun t => t.1.isNone).map (·.2)).toList
  let mut data := "import SolveChess.Replay\n" ++
    "".intercalate ((List.range blocks).map fun b => s!"import {mod}.D{b}\n")
  data := data ++ s!"\n/-! {generatedMark}\n\n{what}\nThe tree holds {rows.size} entries. Each is a position code and its bound.\n-/\n\n" ++ header
  data := data ++ "set_option compiler.extract_closed false\n\n" ++ above pieces.joins
  data := data ++ s!"\ndef root : Tree := {rootTerm}\n\n"
  data := data ++ s!"/-- The check each entry must pass. -/\ndef entry : Nat → Nat → Bool := {test}\n\nend {mod}\n"
  written := written.push (folder / "Data.lean", data)
  -- Up to 32 modules, so that every core has work. Each holds the theorems
  -- for a run of subtrees and for the entries above them. A module checks
  -- its theorems one at a time. Checked together they took as long on one
  -- module of the one-pawn win and needed 4.7 GB in place of 0.8 GB.
  let count := max pieces.chunks.size pieces.tops.size
  let files := max 1 (min 32 (count / 16))
  let step := (count + files - 1) / files
  for f in [0:files] do
    let mut text := s!"import {mod}.Data\n\n" ++ generated ++ header ++
      "set_option maxHeartbeats 0\nset_option Elab.async false\n\n"
    for j in [f * step : min count ((f + 1) * step)] do
      if j < pieces.chunks.size then
        text := text ++ s!"theorem c{j} : s{j}.all entry = true := by decide +kernel\n"
      if let some (k, v) := pieces.tops[j]? then
        text := text ++ s!"theorem e{j} : entry {k} {v} = true := by decide +kernel\n"
    written := written.push (folder / s!"C{f}.lean", text ++ s!"\nend {mod}\n")
  -- The theorems that join a block, one module for each block.
  let checks := "".intercalate ((List.range files).map fun f => s!"import {mod}.C{f}\n")
  for b in [0:blocks] do
    written := written.push (folder / s!"P{b}.lean",
      checks ++ "\n" ++ generated ++ header ++ within b pieces.proofs ++ s!"\nend {mod}\n")
  let mut last := checks ++ "".intercalate ((List.range blocks).map fun b => s!"import {mod}.P{b}\n")
  last := last ++ "\n" ++ generated ++ header ++ above pieces.proofs
  last := last ++ s!"\n/-- Every entry of the tree passes its check. -/\ntheorem ok : root.all entry = true := {proof}\n\nend {mod}\n"
  -- Nothing has been written so far. Stop here if the folder holds
  -- anything an earlier export did not write.
  let old ← claim target side
  IO.FS.createDirAll folder
  for (path, text) in written do IO.FS.writeFile path text
  IO.FS.writeFile (target.folder / s!"{side}.lean") last
  -- An earlier export may have had more parts.
  for path in old do
    unless written.any fun file => file.1.fileName == path.fileName do IO.FS.removeFile path
  IO.println s!"{dir}: wrote {plural rows.size "entry" "entries"} for {side} as {mod}, in {plural (pieces.chunks.size + pieces.tops.size) "theorem" "theorems"} across {plural files "module" "modules"}, with the tree in {plural blocks "block" "blocks"}"

def solveFor (c : Color) (label : String) (all : Array Position) (starts : List Position)
    (out : Option Target := none) (printRows useRules : Bool := false) : IO Unit := do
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
    | none =>
      IO.println s!"{label} {side}: the start {fen s} is outside this family"
      -- `run` stops an export with such a start before either side is written.
      noExport out s!"{label} {side}"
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
      -- A second certificate. A defense stops where the attacker has only a
      -- king, because the lone-king rule covers those positions with no entry.
      -- The holder prefers moves into rows that are already listed.
      let mated := fun j => values[j]! == 150 && (nodes[j]!).fixed.isSome
      let accepted := fun (n code : Nat) =>
        let j := code / 2
        let v := values[j]!
        if attacking then mated j || (if code % 2 == 1 then v ≥ 1 else n < v && n ≤ 99)
        else !mated j && (if code % 2 == 1 then v == 0 else 99 ≤ n || v ≤ n + 1)
      let picks := fun i => (nodes[i]!).own == attacking
      let options := fun i =>
        let nd := nodes[i]!
        let n := values[i]!
        if nd.fixed.isSome then #[]
        else if !attacking && (n ≥ 150 || (!nd.own && n ≥ 100)) then #[]
        else if picks i then (nd.next.filter (accepted n)).map (· / 2)
        else if !attacking && n ≥ 99 then (nd.next.filter (· % 2 == 1)).map (· / 2)
        else nd.next.map (· / 2)
      let free := if attacking then Array.replicate all.size false
        else parMap all fun p => decide (OnlyKing c p.board)
      -- The score looks a few plies ahead. Try several depths and keep the smallest walk.
      let mut best := pickRows all.size picks options free (scores all.size picks options free 0) row
      let mut sizes := #[best.size]
      for rounds in [1, 2, 3, 4, 6, 8] do
        let next := pickRows all.size picks options free (scores all.size picks options free rounds) row
        sizes := sizes.push next.size
        if next.size < best.size then best := next
      let small := Table.hashed (best.map fun i => entries[i]!)
      let rule : Upper := if attacking then fun _ => 150 else loneKing c
      let fine := (parMap small.entries fun e =>
        small.shows e && (if attacking then decide (LowerOK noKeys c small.lower e.position)
        else decide (UpperOK noKeys c (small.upperWith rule) e.position))).all id
      unless fine do fail s!"{label} {side}: the smaller certificate from {fen s} was rejected"
      unless free[row]! || small.find? s == some bound do
        fail s!"{label} {side}: the smaller certificate from {fen s} does not hold its start"
      IO.println s!"{label} {side}: a smaller checked certificate from {fen s} has {plural best.size "entry" "entries"}{if attacking then "" else ", beside the lone-king rule"}. Sizes with the score 0, 1, 2, 3, 4, 6 and 8 plies deep: {sizes}"
      -- What each idea saves by itself in a defense. The first walk plays the
      -- moves of the first certificate and stops at the rule. The second has
      -- no rule and prefers rows already listed, at its best depth.
      unless attacking do
        let none := Array.replicate all.size false
        let ruleOnly := (reach all.size (fun i => if free[i]! then #[] else chosen i) row).filter
          fun i => !free[i]!
        let reuseOnly := [0, 1, 2, 3, 4, 6, 8].foldl (fun least rounds =>
          min least (pickRows all.size picks options none (scores all.size picks options none rounds) row).size)
          all.size
        IO.println s!"{label} {side}: the first certificate needs {plural ruleOnly.size "entry" "entries"} when it stops at the lone-king rule. Without the rule, preferring rows already listed needs {reuseOnly}. Neither of these two was checked as a table."
      if let some dir := out then
        -- A win is written without a rule, so take whichever certificate is smaller.
        let chosenRows := if attacking && rows.size ≤ best.size then rows else best
        exportCert dir c attacking
          s!"From {fen s} with {side} as the attacker: {kind}.{if attacking then "" else " The lone-king rule covers the positions where the attacker has only a king."}"
          (chosenRows.map fun i => entries[i]!)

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
    solveFor c "Duel" all starts none printRows useRules

def run (spec : String) (starts : List Position) (out : Option Target) (printRows : Bool) : IO Unit := do
  if spec == "duel" || spec == "duel-full" then
    if out.isSome then fail "Use --from with a start to export a duel certificate"
    return ← duel starts printRows (spec == "duel")
  unless spec.toList.all fun ch => (parsePiece ch).isSome do
    fail s!"Cannot read the pieces \"{spec}\". Use Q, R, B, N or P, in lower case for Black."
  let material := normalize (spec.toList.filterMap parsePiece)
  let families := closure [material] []
  let all := families.foldl (fun acc m => acc ++ positions m) #[]
  let label := name material
  IO.println s!"{label}: {all.size} positions in {families.map name}"
  -- An export needs its start in the family. Stop before either side is
  -- written or dropped. The test is by hash, as the solver's index is.
  if let some target := out then
    for s in starts do
      let wanted := keyHash (positionKey s)
      unless (parMap all fun p => keyHash (positionKey p) == wanted).any id do
        fail s!"{label}: the start {fen s} is outside this family, so --export wrote nothing. The files under {target.name} are unchanged."
  for c in [Color.white, Color.black] do
    let side := if c == .white then "White" else "Black"
    if all.all fun p => decide (OnlyKing c p.board) then
      IO.println s!"{label} {side}: only a king throughout, so the lone-king rule gives bound zero"
      if let some target := out then dropExport target side
    else solveFor c label all starts out printRows

/-- Store the board as data. A move otherwise adds a layer to every later
    lookup. Each piece is built again, so that no two listed positions
    share an object. Threads that read shared pieces contend for their
    reference counts. -/
def packed (p : Position) : Position :=
  { p with board := p.board.pack }

/-- Give every core a worker thread before any small batch runs. The walk
    below starts with batches of one task. The task pool adds a worker only
    when none is idle, and a run that began that way often stayed on one
    thread to its end. From a king and queen against a king, four runs
    without this call took 2 min 25 s and three runs with it took 21 s. -/
def wakeWorkers : IO Unit := do
  let sums := parMap (Array.range 96000) fun i => (List.range 200).foldl (· + ·) i
  unless sums.size == 96000 do fail "the task pool lost work"

/-- Every position play can reach from `start` in the solver's graph, breadth
    first. A position with no legal move or with nonadjacent kings alone is
    listed and not expanded, as in `node`. The walk ignores the clock and
    repetition. It stops with an error once it has listed more than `limit`
    positions, after reporting how far it got. -/
def reachable (start : Position) (limit : Nat) : IO (Array Position) := do
  let first := packed start
  let mut all : Array Position := #[first]
  let mut rows : Std.HashMap UInt64 Nat :=
    (Std.HashMap.emptyWithCapacity 1024).insert (keyHash (positionKey first)) 0
  let mut second : Array UInt64 := #[keyHash2 (positionKey first)]
  -- A slice holds every successor at once. A full board has more moves
  -- and larger records, so its slices are smaller.
  let pieces := (Square.all.filter fun sq => (start.board sq).isSome).length
  let slice := if pieces ≤ 8 then 65536 else 8192
  let mut low := 0
  let mut depth := 0
  let mut edges := 0
  while low < all.size do
    let high := all.size
    let mut i := low
    while i < high do
      let stop := min high (i + slice)
      let found := parMap (all.extract i stop) fun p =>
        if OnlyNonAdjacentKings p.board then #[]
        else (fastLegalMoves p).toArray.map fun m =>
          let q := packed (applyMove p m)
          (keyHash (positionKey q), keyHash2 (positionKey q), q)
      for group in found do
        edges := edges + group.size
        for (hash, hash2, q) in group do
          match rows.get? hash with
          | some row =>
            -- The index trusts the hash, so a clash would drop a position silently.
            unless second[row]! == hash2 do
              fail s!"two reachable keys share the hash {hash}"
          | none =>
            rows := rows.insert hash all.size
            second := second.push hash2
            all := all.push q
      if all.size > limit then
        fail s!"more than {limit} positions: stopped {depth + 1} plies from {fen start} with {all.size} listed, {stop - low} of the {high - low} positions at {depth} plies expanded, and {edges} moves generated"
      i := stop
    depth := depth + 1
    IO.println s!"{depth} plies from the start: {all.size - high} new positions, {all.size} in all"
    low := high
  return all

/-- Solve the positions reachable from one start, for each attacker, and
    extract the certificate for that start. -/
def runFrom (start : Position) (limit : Nat) (out : Option Target := none) : IO Unit := do
  wakeWorkers
  let began ← IO.monoMsNow
  let all ← reachable start limit
  let label := s!"From {fen start}"
  IO.println s!"{label}: {all.size} positions reachable, listed in {(← IO.monoMsNow) - began} ms"
  for c in [Color.white, Color.black] do
    let side := if c == .white then "White" else "Black"
    if all.all fun p => decide (OnlyKing c p.board) then
      IO.println s!"{label} {side}: only a king throughout, so the lone-king rule gives bound zero"
      if let some target := out then dropExport target side
    else solveFor c label all [start] out

/-! ## A search for one side alone

`runFrom` solves a start for both attackers and needs every position play
can reach. A win needs less. The attacker may give up moves, and a
position it gives up on counts as bound zero. Both changes can only lower
the bounds found, so every positive bound is still a lower bound and the
certificate check is unchanged. If the start comes out at zero the search
says nothing.

A defense needs less as well. There the defender gives up, which can only
raise the bounds found, so each is still an upper bound. If the start
comes out above zero the search says nothing. See `lookHold`.

Positions are kept as the numbers of `Replay.code`, at about 80 bytes
each in place of about 650 for a board stored as data. -/

/-- A position code as a hash table key. The default hash of a number
    keeps its low 64 bits, which hold only thirteen squares. -/
structure Code where
  n : Nat
  deriving BEq

instance : Hashable Code where
  hash c := mix (mix (mix (mix c.n.toUInt64 (c.n >>> 64).toUInt64) (c.n >>> 128).toUInt64)
    (c.n >>> 192).toUInt64) (c.n >>> 256).toUInt64

/-- The attacker never underpromotes and never makes a second queen. -/
def attackerPlays (p : Position) (m : Move) : Bool :=
  match m.promotion with
  | none => true
  | some .queen => !Square.all.any fun sq => p.board sq == some ⟨p.sideToMove, .queen⟩
  | some _ => false

/-- The attacker gives up where it has only a king, and where the
    defender has a piece other than its king and pawns. -/
def givenUp (c : Color) (board : Board) : Bool :=
  decide (OnlyKing c board) || Square.all.any fun sq =>
    match board sq with
    | some piece => piece.color != c && piece.kind != .king && piece.kind != .pawn
    | none => false

/-- The moves the one-sided search follows from a position, out of its
    legal ones. -/
def movesOne (c : Color) (p : Position) (legal : List Move) : List Move :=
  if givenUp c p.board then []
  else if p.sideToMove = c then legal.filter (attackerPlays p) else legal

/-- What the walk learns at one position: its bound where play stops,
    whose turn it is, and the code and reset flag of each move it follows. -/
structure Seen where
  fixed : Option Nat
  own : Bool
  next : Array (Nat × Bool)
  /-- The lone-king rule covers this position, so it needs no entry. -/
  free : Bool := false
  deriving Inhabited

def lookOne (c : Color) (k : Nat) : Seen :=
  let p := packed (Replay.decode k)
  let legal := fastLegalMoves p
  if legal.isEmpty then
    let mate := Fast.fastInCheck p.board p.sideToMove && p.sideToMove.opponent == c
    ⟨some (if mate then 150 else 0), false, #[], false⟩
  else
    let moves := movesOne c p legal
    -- No move is left where the attacker gave up, on the board or on its moves.
    if moves.isEmpty then ⟨some 0, false, #[], false⟩
    else ⟨none, decide (p.sideToMove = c), moves.toArray.map fun m =>
      (Replay.code (applyMove p m), resetsHalfMoveClock p m), false⟩

/-- A side has a piece other than its king and pawns. -/
def hasPiece (c : Color) (board : Board) : Bool :=
  Square.all.any fun sq =>
    match board sq with
    | some piece => piece.color == c && piece.kind != .king && piece.kind != .pawn
    | none => false

/-- What the walk learns at one position in a search for a defense
    against `c`. Here the defender gives up. It never promotes, and where
    `c` has a piece other than its king and pawns the position counts as
    won for `c`. Both can only raise the bounds found, so each bound is
    still an upper bound. `c` keeps every legal move. Where `c` has only a
    king the lone-king rule gives zero. -/
def lookHold (c : Color) (k : Nat) : Seen :=
  let p := packed (Replay.decode k)
  let legal := fastLegalMoves p
  if legal.isEmpty then
    let mate := Fast.fastInCheck p.board p.sideToMove && p.sideToMove.opponent == c
    ⟨some (if mate then 150 else 0), false, #[], false⟩
  else if OnlyKing c p.board then ⟨some 0, false, #[], true⟩
  else if hasPiece c p.board then ⟨some 150, false, #[], false⟩
  else
    let own := decide (p.sideToMove = c)
    let moves := if own then legal else legal.filter fun m => m.promotion.isNone
    -- A defender left with promotions alone gives up.
    if moves.isEmpty then ⟨some 150, false, #[], false⟩
    else ⟨none, own, moves.toArray.map fun m =>
      (Replay.code (applyMove p m), resetsHalfMoveClock p m), false⟩

/-- The positions the one-sided search can reach from `start`, as codes,
    with the solver's record for each. The walk builds the records as it
    goes, so the table of rows stays on one thread. Handing a table of
    4.9 million rows to the worker threads committed 27 GB at once, and
    one of 18.7 million rows more than 100 GB. -/
def walkOne (look : Nat → Seen) (start : Position) (limit : Nat) :
    IO (Array Nat × Array Node × Array Bool) := do
  let first := Replay.code start
  let mut all : Array Nat := #[first]
  let mut nodes : Array Node := #[]
  let mut free : Array Bool := #[]
  let mut rows : Std.HashMap Code Nat := (Std.HashMap.emptyWithCapacity 1024).insert ⟨first⟩ 0
  let mut low := 0
  let mut depth := 0
  let mut edges := 0
  while low < all.size do
    let high := all.size
    let mut i := low
    while i < high do
      let stop := min high (i + 65536)
      for seen in parMap (all.extract i stop) look do
        let mut next : Array Nat := Array.mkEmpty seen.next.size
        for (k, reset) in seen.next do
          let row ← match rows.get? ⟨k⟩ with
            | some row => pure row
            | none =>
              rows := rows.insert ⟨k⟩ all.size
              all := all.push k
              pure (all.size - 1)
          next := next.push (2 * row + (if reset then 1 else 0))
        edges := edges + next.size
        nodes := nodes.push ⟨seen.fixed, seen.own, next⟩
        free := free.push seen.free
      if all.size > limit then
        fail s!"more than {limit} positions: stopped {depth + 1} plies from {fen start} with {all.size} listed, {stop - low} of the {high - low} positions at {depth} plies expanded, and {edges} moves generated"
      i := stop
    depth := depth + 1
    report s!"{depth} plies from the start: {all.size - high} new positions, {all.size} in all"
    low := high
  report s!"The one-sided walk ends {depth} plies from the start with {all.size} positions and {edges} moves"
  return (all, nodes, free)

/-- Search for a win of `c` from one start and extract its certificate. -/
def runWin (c : Color) (start : Position) (limit : Nat) (out : Option Target := none) :
    IO Unit := do
  wakeWorkers
  let side := if c == .white then "White" else "Black"
  let label := s!"From {fen start} {side}"
  if let some target := out then discard <| claim target side
  let began ← IO.monoMsNow
  let (all, nodes, _) ← walkOne (lookOne c) start limit
  unless nodes.size == all.size do fail s!"{label}: {nodes.size} records for {all.size} positions"
  let built ← IO.monoMsNow
  let (values, sweeps) := iterate nodes (nodes.map fun nd => nd.fixed.getD 0) 0
  let solved ← IO.monoMsNow
  let won := (values.filter (· > 0)).size
  report s!"{label}: {all.size} positions, {won} with a positive bound, {sweeps} sweeps. Walk {built - began} ms, solve {solved - built} ms"
  let bound := values[0]!
  if bound == 0 then
    IO.println s!"{label}: the one-sided search finds no win from the start. This says nothing about the result. The attacker never underpromotes, never makes a second queen, and gives up where the defender promotes."
    noExport out label
    return
  report s!"{label}: win below clock {bound}"
  let mated := fun j => values[j]! == 150 && (nodes[j]!).fixed.isSome
  let accepted := fun (n code : Nat) =>
    let j := code / 2
    let v := values[j]!
    mated j || (if code % 2 == 1 then v ≥ 1 else n < v && n ≤ 99)
  let picks := fun i => (nodes[i]!).own
  let options := fun i =>
    let nd := nodes[i]!
    if nd.fixed.isSome then #[]
    else if nd.own then (nd.next.filter (accepted values[i]!)).map (· / 2)
    else nd.next.map (· / 2)
  let free := Array.replicate all.size false
  let mut best := pickRows all.size picks options free (scores all.size picks options free 0) 0
  let mut sizes := #[best.size]
  for rounds in [1, 2, 3, 4, 6, 8] do
    let next := pickRows all.size picks options free (scores all.size picks options free rounds) 0
    sizes := sizes.push next.size
    if next.size < best.size then best := next
  -- Only the chosen rows go to the worker threads.
  let entries := parMap (best.map fun i => (all[i]!, values[i]!)) fun (k, n) =>
    (⟨packed (Replay.decode k), n⟩ : Entry)
  let small := Table.hashed entries
  -- The certificate is checked with the reference conditions, as a table of its own.
  let fine := (parMap small.entries fun e =>
    small.shows e && decide (LowerOK noKeys c small.lower e.position)).all id
  unless fine do fail s!"{label}: the certificate was rejected"
  unless small.find? start == some bound do fail s!"{label}: the certificate does not hold its start"
  let checked ← IO.monoMsNow
  IO.println s!"{label}: a checked certificate has {plural best.size "entry" "entries"}. Sizes with the score 0, 1, 2, 3, 4, 6 and 8 plies deep: {sizes}. Extraction and check {checked - solved} ms"
  if let some dir := out then
    exportCert dir c true
      s!"From {fen start} with {side} as the attacker: win below clock {bound}. Found by a one-sided search in which the attacker never underpromotes and never makes a second queen."
      entries

/-- Search for a defense of `defender` from one start and extract its
    certificate. The certificate bounds the other side at zero. -/
def runHold (defender : Color) (start : Position) (limit : Nat) (out : Option Target := none) :
    IO Unit := do
  wakeWorkers
  let c := defender.opponent
  let side := if c == .white then "White" else "Black"
  let label := s!"From {fen start} against {side}"
  if let some target := out then discard <| claim target side
  let began ← IO.monoMsNow
  let (all, nodes, free) ← walkOne (lookHold c) start limit
  unless nodes.size == all.size do fail s!"{label}: {nodes.size} records for {all.size} positions"
  let built ← IO.monoMsNow
  let (values, sweeps) := iterate nodes (nodes.map fun nd => nd.fixed.getD 0) 0
  let solved ← IO.monoMsNow
  let held := (values.filter (· == 0)).size
  report s!"{label}: {all.size} positions, {held} with bound zero, {sweeps} sweeps. Walk {built - began} ms, solve {solved - built} ms"
  let bound := values[0]!
  unless bound == 0 do
    IO.println s!"{label}: the one-sided search finds no defense from the start. Its bound there is {bound}. This says nothing about the result. The defender never promotes and gives up where the attacker has a piece other than its king and pawns."
    noExport out label
    return
  report s!"{label}: no win at any clock"
  let mated := fun j => values[j]! == 150 && (nodes[j]!).fixed.isSome
  let accepted := fun (n code : Nat) =>
    let j := code / 2
    let v := values[j]!
    !mated j && (if code % 2 == 1 then v == 0 else 99 ≤ n || v ≤ n + 1)
  let picks := fun i => !(nodes[i]!).own
  let options := fun i =>
    let nd := nodes[i]!
    let n := values[i]!
    if nd.fixed.isSome then #[]
    else if n ≥ 150 || (!nd.own && n ≥ 100) then #[]
    else if picks i then (nd.next.filter (accepted n)).map (· / 2)
    else if n ≥ 99 then (nd.next.filter (· % 2 == 1)).map (· / 2)
    else nd.next.map (· / 2)
  let mut best := pickRows all.size picks options free (scores all.size picks options free 0) 0
  let mut sizes := #[best.size]
  for rounds in [1, 2, 3, 4, 6, 8] do
    let next := pickRows all.size picks options free (scores all.size picks options free rounds) 0
    sizes := sizes.push next.size
    if next.size < best.size then best := next
  -- Only the chosen rows go to the worker threads.
  let entries := parMap (best.map fun i => (all[i]!, values[i]!)) fun (k, n) =>
    (⟨packed (Replay.decode k), n⟩ : Entry)
  let small := Table.hashed entries
  -- The certificate is checked with the reference conditions, beside the rule.
  let fine := (parMap small.entries fun e =>
    small.shows e && decide (UpperOK noKeys c (small.upperWith (loneKing c)) e.position)).all id
  unless fine do fail s!"{label}: the certificate was rejected"
  unless free[0]! || small.find? start == some 0 do
    fail s!"{label}: the certificate does not hold its start"
  let checked ← IO.monoMsNow
  IO.println s!"{label}: a checked certificate has {plural best.size "entry" "entries"}, beside the lone-king rule. Sizes with the score 0, 1, 2, 3, 4, 6 and 8 plies deep: {sizes}. Extraction and check {checked - solved} ms"
  if let some dir := out then
    exportCert dir c false
      s!"From {fen start} with {side} as the attacker: no win at any clock. The lone-king rule covers the positions where the attacker has only a king. Found by a one-sided search in which the defender never promotes and gives up where the attacker has a piece other than its king and pawns."
      entries

/-! ## A defense search that lists only what its proof needs

`runHold` lists every position its walk can reach before it solves any.
`runLazy` keeps one move for the defender at each position and follows
every move of the attacker. A position is lost once the attacker has
mated or can promote there, once the attacker can move to a lost
position, or once every move of the defender leads to one. The defender
then takes its next move. The search ends when every position play can
reach under the chosen moves has been looked at and none is lost. Those
positions, each with bound zero, are the certificate. Its check is the
one `runHold` uses, so a poor order of moves costs time and not
soundness. -/

/-- The moves a pawn of `c` on `sq` needs to promote. -/
def pawnSteps (c : Color) (sq : Square) : Nat :=
  match c with
  | .white => if sq.rank.val == 1 then 5 else 7 - sq.rank.val
  | .black => if sq.rank.val == 6 then 5 else sq.rank.val

/-- King moves between two squares. -/
def apart (a b : Square) : Nat :=
  let gap := fun (x y : Nat) => if x ≥ y then x - y else y - x
  max (gap a.file.val b.file.val) (gap a.rank.val b.rank.val)

/-- The pieces the ordering looks at: the pawns of the attacker `c`, the
    pawns and king of the defender, the attacker's king and every occupied
    square. -/
structure Pawns where
  pawns : Array Square := #[]
  blockers : Array Square := #[]
  king : Option Square := none
  rival : Option Square := none
  full : Array Square := #[]

def pawnsOf (c : Color) (board : Board) : Pawns := Id.run do
  let mut out : Pawns := {}
  for sq in Square.all do
    match board sq with
    | some piece =>
      out := { out with full := out.full.push sq }
      if piece.color == c then
        if piece.kind == .pawn then out := { out with pawns := out.pawns.push sq }
        else if piece.kind == .king then out := { out with rival := some sq }
      else if piece.kind == .king then out := { out with king := some sq }
      else if piece.kind == .pawn then out := { out with blockers := out.blockers.push sq }
    | none => pure ()
  return out

/-- How bad a board looks for the side that defends against `c`, with `c`
    to move. Lower is better. It only orders the defender's moves, and the
    weights were set by trial on the four-pawn start. -/
def worry (c : Color) (board : Board) : Nat := Id.run do
  let it := pawnsOf c board
  let some king := it.king | return 0
  let some rival := it.rival | return 0
  let last : Fin 8 := if c == .white then 7 else 0
  let gap := fun (x y : Nat) => if x ≥ y then x - y else y - x
  let mut total := 1000 * it.pawns.size + 60 * (8 - it.blockers.size)
  for sq in it.pawns do
    let ahead := fun (r : Nat) => if c == .white then r > sq.rank.val else r < sq.rank.val
    let blocked := it.blockers.any fun b => b.file == sq.file && ahead b.rank.val
    let reach := apart king ⟨sq.file, last⟩
    -- A free pawn outruns a king that is outside its square.
    if !blocked && reach + 1 > pawnSteps c sq then
      total := total + 200 * (reach + 1 - pawnSteps c sq)
    total := total + 10 * reach
  -- A pawn of the defender that the attacker can take for nothing.
  for b in it.blockers do
    let beside := fun (x : Square) => gap x.file.val b.file.val == 1
    let hit := apart rival b ≤ 1 || it.pawns.any fun x => beside x &&
      (if c == .white then x.rank.val + 1 == b.rank.val else x.rank.val == b.rank.val + 1)
    let held := apart king b ≤ 1 || it.blockers.any fun x => beside x &&
      (if c == .white then x.rank.val == b.rank.val + 1 else x.rank.val + 1 == b.rank.val)
    if hit && !held then total := total + 300
  return total

/-- Where the defender gives up at once, with the attacker `c` to move.
    Giving up costs the search a defense it might have found and never
    its soundness.

    - The defender has fewer pawns than the attacker.
    - A pawn of `c` has nothing ahead of it on its file, no pawn of the
      defender guards a square on its way, and the defender's king is too
      far from the promotion square to stop it. -/
def hopeless (c : Color) (board : Board) : Bool := Id.run do
  let it := pawnsOf c board
  if it.blockers.size < it.pawns.size then return true
  let some king := it.king | return false
  let last : Fin 8 := if c == .white then 7 else 0
  let gap := fun (x y : Nat) => if x ≥ y then x - y else y - x
  for sq in it.pawns do
    let ahead := fun (r : Nat) => if c == .white then r > sq.rank.val else r < sq.rank.val
    let clear := !it.full.any fun x => x.file == sq.file && ahead x.rank.val
    -- A pawn of the defender on a neighboring file guards the square one
    -- rank nearer to its own side of the board.
    let guarded := it.blockers.any fun b => gap b.file.val sq.file.val == 1 &&
      (if c == .white then b.rank.val > sq.rank.val + 1 else b.rank.val + 1 < sq.rank.val)
    if clear && !guarded && apart king ⟨sq.file, last⟩ > pawnSteps c sq then return true
  return false

/-- The positions the defender can move to, as codes, the most promising
    first. The defender never promotes. -/
def orderDefense (c : Color) (p : Position) (legal : List Move) : Array Nat :=
  let scored := (legal.filter fun m => m.promotion.isNone).toArray.zipIdx.map fun (m, i) =>
    let q := applyMove p m
    (worry c q.board, i, Replay.code q)
  (scored.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)).map (·.2.2)

/-- The attacker's moves with pawn moves and captures last, so that the
    search looks at them first. -/
def orderAttack (c : Color) (p : Position) (legal : List Move) : Array Move :=
  let weight := fun (m : Move) =>
    let pawn : Bool := match p.board m.fromSq with
      | some piece => piece.kind == .pawn
      | none => false
    (if pawn then 100 + (7 - pawnSteps c m.toSq) else 0) + (if (p.board m.toSq).isSome then 50 else 0)
  ((legal.toArray.zipIdx.map fun (m, i) => (weight m, i, m)).qsort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)).map (·.2.2)

/-- What the search knows. Positions are numbered as they are first met. -/
structure Lazy where
  codes : Array Nat := #[]
  rows : Std.HashMap Code Nat := {}
  /-- 0 not looked at, 1 the attacker moves, 2 the defender moves, 3 play
      stops safely, 4 the lone-king rule covers it, 5 lost. -/
  state : Array UInt8 := #[]
  /-- What the proof needs next: every move of the attacker, or the one
      move the defender chose. -/
  kids : Array (Array Nat) := #[]
  /-- How many moves the defender has given up, in its order of preference. -/
  tried : Array Nat := #[]
  /-- The positions that have this one among their `kids`. -/
  preds : Array (Array Nat) := #[]
  /-- The last pass that reached this position. -/
  stamp : Array Nat := #[]
  losses : Nat := 0
  looked : Nat := 0

abbrev LazyM := StateM Lazy

/-- The number of a position, new or old. -/
def Lazy.intern (k : Nat) : LazyM Nat := modifyGet fun z =>
  match z.rows.get? ⟨k⟩ with
  | some j => (j, z)
  | none => (z.codes.size, { z with
      rows := z.rows.insert ⟨k⟩ z.codes.size, codes := z.codes.push k, state := z.state.push 0,
      kids := z.kids.push #[], tried := z.tried.push 0, preds := z.preds.push #[],
      stamp := z.stamp.push 0 })

/-- What is known of the position with code `k`, or 0 if it is not listed. -/
def Lazy.stateOf (k : Nat) : LazyM UInt8 := modifyGet fun z =>
  ((match z.rows.get? ⟨k⟩ with
    | some j => z.state[j]!
    | none => 0), z)

/-- Give the defender at `q` a move from number `t` on that is not lost.
    It prefers a position already looked at and not lost, and otherwise
    takes the first. Returns false if none is left. -/
def Lazy.choose (q : Nat) (cand : Array Nat) (t : Nat) : LazyM Bool := do
  let mut first : Option Nat := none
  let mut pick : Option Nat := none
  for u in [t:cand.size] do
    let s ← Lazy.stateOf cand[u]!
    if s == 5 then continue
    if first.isNone then first := some u
    if s != 0 then
      pick := some u
      break
  match first with
  | none =>
    modify fun z => { z with tried := z.tried.set! q cand.size }
    return false
  | some low =>
    let j ← Lazy.intern cand[pick.getD low]!
    modify fun z => { z with
      kids := z.kids.set! q #[j], tried := z.tried.set! q low, preds := z.preds.modify j (·.push q) }
    return true

/-- Mark `i` lost and follow what that costs. The attacker loses nothing by
    moving to a lost position, so a position from which it can is lost. A
    defender that chose a lost position takes its next move. Returns each
    new choice with the position that made it. -/
def Lazy.lose (c : Color) (i : Nat) : LazyM (Array (Nat × Nat)) := do
  if (← get).state[i]! == 5 then return #[]
  modify fun z => { z with state := z.state.set! i 5 }
  let mut dead := #[i]
  let mut work : Array (Nat × Nat) := #[]
  while !dead.isEmpty do
    let x := dead.back!
    dead := dead.pop
    let above := (← get).preds[x]!
    modify fun z => { z with losses := z.losses + 1, preds := z.preds.set! x #[] }
    for q in above do
      let s := (← get).state[q]!
      if s == 1 then
        modify fun z => { z with state := z.state.set! q 5 }
        dead := dead.push q
      else if s == 2 && ((← get).kids[q]!)[0]! == x then
        let p := packed (Replay.decode (← get).codes[q]!)
        let cand := orderDefense c p (fastLegalMoves p)
        let t := (← get).tried[q]!
        if ← Lazy.choose q cand t then
          work := work.push (((← get).kids[q]!)[0]!, q)
        else
          modify fun z => { z with state := z.state.set! q 5 }
          dead := dead.push q
  return work

/-- Look at position `i` for the first time. Returns the positions the
    proof now needs, each with the position that needs it. -/
def Lazy.look (c : Color) (i : Nat) : LazyM (Array (Nat × Nat)) := do
  let p := packed (Replay.decode (← get).codes[i]!)
  let legal := fastLegalMoves p
  modify fun z => { z with looked := z.looked + 1 }
  if legal.isEmpty then
    if Fast.fastInCheck p.board p.sideToMove && p.sideToMove.opponent == c then
      return ← Lazy.lose c i
    modify fun z => { z with state := z.state.set! i 3 }
    return #[]
  if OnlyKing c p.board then
    modify fun z => { z with state := z.state.set! i 4 }
    return #[]
  if hasPiece c p.board then return ← Lazy.lose c i
  if p.sideToMove == c then
    -- The defender gives up once the attacker promotes.
    if legal.any fun m => m.promotion.isSome then return ← Lazy.lose c i
    if hopeless c p.board then return ← Lazy.lose c i
    let mut mine : Array Nat := #[]
    for m in orderAttack c p legal do
      let j ← Lazy.intern (Replay.code (applyMove p m))
      if (← get).state[j]! == 5 then return ← Lazy.lose c i
      mine := mine.push j
    for j in mine do
      modify fun z => { z with preds := z.preds.modify j (·.push i) }
    modify fun z => { z with state := z.state.set! i 1, kids := z.kids.set! i mine }
    return mine.map fun j => (j, i)
  else
    modify fun z => { z with state := z.state.set! i 2 }
    if ← Lazy.choose i (orderDefense c p legal) 0 then
      return #[(((← get).kids[i]!)[0]!, i)]
    else
      -- `lose` skips a position already marked, so mark it as open first.
      modify fun z => { z with state := z.state.set! i 0 }
      return ← Lazy.lose c i

/-- Search for a defense of `defender` from one start, looking only at
    what the proof needs, and extract its certificate. -/
def runLazy (defender : Color) (start : Position) (limit : Nat) (out : Option Target := none) :
    IO Unit := do
  let c := defender.opponent
  let side := if c == .white then "White" else "Black"
  let label := s!"From {fen start} against {side}"
  if let some target := out then discard <| claim target side
  let began ← IO.monoMsNow
  let first := Replay.code start
  -- Every table gets its full size at once. Grown a step at a time, the
  -- tables of 1.0 million positions committed 5.5 GB with 0.3 GB in use.
  let room := limit + 4096
  let mut z : Lazy := {
    codes := (Array.mkEmpty room).push first,
    rows := (Std.HashMap.emptyWithCapacity room).insert ⟨first⟩ 0,
    state := (Array.mkEmpty room).push 0, kids := (Array.mkEmpty room).push #[],
    tried := (Array.mkEmpty room).push 0, preds := (Array.mkEmpty room).push #[],
    stamp := (Array.mkEmpty room).push 0 }
  let mut pass := 0
  let mut dirty := true
  let mut told := 0
  let mut deepest := 0
  let mut stack : Array (Nat × Nat) := Array.mkEmpty (room / 4)
  while dirty && z.state[0]! != 5 do
    dirty := false
    pass := pass + 1
    let before := z.losses
    stack := stack.push (0, 0)
    while !stack.isEmpty do
      if stack.size > deepest then deepest := stack.size
      let (i, parent) := stack.back!
      stack := stack.pop
      if z.stamp[i]! == pass || z.state[i]! == 5 then continue
      -- Skip work whose parent is lost or has chosen another move.
      let above := z.state[parent]!
      if i != 0 && (above == 5 || (above == 2 && (z.kids[parent]!)[0]! != i)) then continue
      z := { z with stamp := z.stamp.set! i pass }
      if z.state[i]! == 0 then
        let (more, next) := (Lazy.look c i).run z
        z := next
        stack := stack ++ more
        if z.codes.size > limit then
          fail s!"more than {limit} positions: stopped from {fen start} with {z.codes.size} listed, {z.looked} looked at and {z.losses} lost"
        if z.looked ≥ told + 1000000 then
          told := z.looked
          report s!"{z.looked} positions looked at, {z.codes.size} listed, {z.losses} lost"
      else if z.state[i]! == 1 || z.state[i]! == 2 then
        for j in z.kids[i]! do
          if z.stamp[j]! != pass then stack := stack.push (j, i)
    if z.losses != before then dirty := true
  let found ← IO.monoMsNow
  report s!"{label}: {z.codes.size} positions listed, {z.looked} looked at, {z.losses} lost, {pass} passes, {deepest} waiting at most. Search {found - began} ms"
  if z.state[0]! == 5 then
    IO.println s!"{label}: the search finds no defense from the start. This says nothing about the result. The defender never promotes and gives up once the attacker can promote."
    noExport out label
    return
  -- The last pass reached exactly the positions the proof needs.
  let mut keys : Array Nat := Array.mkEmpty z.codes.size
  let mut bad := 0
  for i in [0:z.codes.size] do
    if z.stamp[i]! == pass then
      let s := z.state[i]!
      if s == 0 || s == 5 then bad := bad + 1
      else if s != 4 then keys := keys.push z.codes[i]!
  unless bad == 0 do fail s!"{label}: {bad} positions the proof needs are open or lost"
  let entries := parMap keys fun k => (⟨packed (Replay.decode k), 0⟩ : Entry)
  let small := Table.hashed entries
  -- The certificate is checked with the reference conditions, beside the
  -- rule. A large table stays on one thread, since sharing one with the
  -- worker threads commits far more memory than it uses.
  let passes := fun (e : Entry) =>
    small.shows e && decide (UpperOK noKeys c (small.upperWith (loneKing c)) e.position)
  let mut fine := true
  if entries.size ≤ 1000000 then fine := (parMap small.entries passes).all id
  else
    for (e, n) in small.entries.zipIdx do
      unless passes e do fine := false
      if (n + 1) % 500000 == 0 then report s!"{n + 1} entries checked"
  unless fine do fail s!"{label}: the certificate was rejected"
  unless z.state[0]! == 4 || small.find? start == some 0 do
    fail s!"{label}: the certificate does not hold its start"
  let checked ← IO.monoMsNow
  IO.println s!"{label}: no win at any clock. A checked certificate has {plural entries.size "entry" "entries"}, beside the lone-king rule. Check {checked - found} ms"
  if let some dir := out then
    exportCert dir c false
      s!"From {fen start} with {side} as the attacker: no win at any clock. The lone-king rule covers the positions where the attacker has only a king. Found by a search that keeps one move for the defender, in which the defender never promotes and gives up once the attacker can promote."
      entries

/-- The options that take one value and may stand anywhere. -/
structure Options where
  rest : List String := []
  out : Option String := none
  limit : Option Nat := none
  winner : Option Color := none
  holder : Option Color := none
  /-- Search for a defense by looking only at what its proof needs. -/
  narrow : Bool := false

/-- Take `--export DIR`, `--limit N`, `--win-for SIDE`, `--hold-for SIDE`
    and `--lazy` out of the arguments. -/
def takeOptions : List String → Except String Options
  | [] => .ok {}
  | ["--export"] => .error "--export needs a folder, such as Certs/TwoPawn"
  | "--export" :: dir :: rest => do
    return { (← takeOptions rest) with out := some dir }
  | ["--limit"] => .error "--limit needs a number"
  | "--limit" :: n :: rest => do
    match n.toNat? with
    | none => .error s!"--limit needs a number, not {n}"
    | some limit => return { (← takeOptions rest) with limit := some limit }
  | ["--win-for"] => .error "--win-for needs white or black"
  | "--win-for" :: side :: rest => do
    let color ← if side == "white" then pure Color.white else if side == "black" then pure Color.black
      else .error s!"--win-for needs white or black, not {side}"
    return { (← takeOptions rest) with winner := some color }
  | ["--hold-for"] => .error "--hold-for needs white or black"
  | "--hold-for" :: side :: rest => do
    let color ← if side == "white" then pure Color.white else if side == "black" then pure Color.black
      else .error s!"--hold-for needs white or black, not {side}"
    return { (← takeOptions rest) with holder := some color }
  | "--lazy" :: rest => do
    return { (← takeOptions rest) with narrow := true }
  | other :: rest => do
    let options ← takeOptions rest
    return { options with rest := other :: options.rest }

end Endings

def main (args : List String) : IO Unit := do
  if args == ["check-duel"] then return ← Endings.checkBands false
  if args == ["check-duel", "--rows"] then return ← Endings.checkBands true
  if let ["verify-duel", file] := args then return ← Endings.replayDuel file
  if let ["shrink-duel", file] := args then return ← Endings.replayDuel file true
  if args.isEmpty then
    Endings.fail "Usage: lake exe endings Q [R ...] [--start \"4k3/8/8/8/8/8/3P4/4K3 w\"], or lake exe endings --from \"4k3/3p4/8/8/8/8/3P4/4K3 w\" [--limit N] [--win-for white | --hold-for black [--lazy]]. Upper case is White, lower case Black. Use duel or duel-full for the pawn pair and --rows for a row dump. Also accepts check-duel [--rows], verify-duel FILE and shrink-duel FILE. Add --export DIR to write the certificate of one start as Lean modules."
  let options ← match Endings.takeOptions args with
    | .ok found => pure found
    | .error message => throw (IO.userError message)
  let args := options.rest
  -- The folder is read, and what it holds is checked, before any search.
  let out ← match options.out with
    | none => pure none
    | some dir => match Endings.parseTarget dir with
      | .ok target => pure (some target)
      | .error message => throw (IO.userError message)
  let limit := options.limit
  if args == ["--from"] then
    Endings.fail "--from needs a placement and a turn, such as \"4k3/3p4/8/8/8/8/3P4/4K3 w\", or startpos"
  -- A family given by a start holds exactly the positions play can reach from it.
  if let "--from" :: text :: rest := args then
    unless rest.isEmpty do
      Endings.fail "after --from and its start, only --limit N, --win-for SIDE, --hold-for SIDE, --lazy and --export DIR may follow"
    let start ← if text == "startpos" then pure initialPosition else
      match Endings.parseStart text with
      | .ok start => pure start
      | .error message => throw (IO.userError message)
    -- With a side named, search for that side's win or defense alone.
    match options.winner, options.holder with
    | some _, some _ => Endings.fail "give --win-for or --hold-for, not both"
    | some c, none =>
      if options.narrow then Endings.fail "--lazy applies only with --hold-for"
      return ← Endings.runWin c start (limit.getD 40000000) out
    | none, some c =>
      -- This search sets its tables to the size of its limit at the start.
      if options.narrow then return ← Endings.runLazy c start (limit.getD 4000000) out
      return ← Endings.runHold c start (limit.getD 40000000) out
    | none, none =>
      if options.narrow then Endings.fail "--lazy applies only with --hold-for"
      if let some target := out then
        for side in ["White", "Black"] do discard <| Endings.claim target side
      return ← Endings.runFrom start (limit.getD 8000000) out
  if limit.isSome then Endings.fail "--limit applies only with --from"
  if options.narrow then Endings.fail "--lazy applies only with --from and --hold-for"
  if options.winner.isSome || options.holder.isSome then
    Endings.fail "--win-for and --hold-for apply only with --from"
  let rec split : List String → Except String (List String × List Position)
    | ["--start"] => .error "--start needs a placement and a turn, such as \"4k3/8/8/8/8/8/3P4/4K3 w\""
    | "--from" :: _ => .error "--from comes first, with its start after it, and takes no family of pieces"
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
    if out.isSome && (specs.length != 1 || starts.length != 1) then
      Endings.fail "--export writes one certificate, so it needs exactly one family and one start"
    if let some target := out then
      for side in ["White", "Black"] do discard <| Endings.claim target side
    for spec in specs do
      Endings.run spec starts out printRows
