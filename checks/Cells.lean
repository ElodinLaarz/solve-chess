import Certs.Regions.Cells.TwoPawn.Data
import Certs.Regions.Cells.Adjacent.Data
import Certs.Regions.Cells.FourPawn.Data

/-! # Tests of the cell checker

    lake env lean -DwarningAsError=true checks/Cells.lean
    lake exe cellTests benchmarks/regions

The first command runs the small cases and proves a closed cell with a
sliding piece in the kernel. The second compares the set operations with the ordinary
rules on every placement of the kings, tries to slip in the 21 mixed boards
and damages accepted certificates.
-/

open SolveChess SolveChess.Cells SolveChess.Bounds SolveChess.Frozen SolveChess.Replay
open SolveChess.Square

namespace CellTests

def men_ (l : List (Square × Color × PieceKind)) : Board :=
  l.foldl (fun b (s, c, k) => b.set s (some ⟨c, k⟩)) .empty

def kings (w b : Square) : Kings := fun | .white => w | .black => b

def allKings : List Kings := Square.all.flatMap fun w => Square.all.map fun b => kings w b

def fits (S : Board) (K : Kings) : Bool :=
  (S (K .white)).isNone && (S (K .black)).isNone && K .white != K .black

def posOf (S : Board) (K : Kings) (c : Color) (ep : Option Square := none) : Position :=
  ⟨(place S K).pack, c, .none, ep⟩

/-- Legal moves read from the set operations alone. -/
def byCells (S : Board) (K : Kings) (c : Color) (ep : Option Square) : List Move :=
  let quiet := diff full (on c (men S) ||| checked S c (men S))
  let land := quiet ||| grabs (fun _ _ => full) S c
  ((Square.all.filter fun s => decide (Near (K c) s) && mem land (K.move c s)).map
      fun s => ⟨K c, s, none⟩) ++
    ((moves S c ep).filter fun km => !mem (barred S c km.1 km.2) K).map (·.2)

def sameMoves (a b : List Move) : Bool :=
  a.length == b.length && a.all (b.contains ·)

/-- Compare checks, legal moves, mobility and en passant for one board. -/
def agree (S : Board) (K : Kings) (c : Color) (ep : Option Square) : Bool :=
  let p := posOf S K c ep
  let real := effectiveEnPassant p
  sameMoves (byCells S K c real) (fastLegalMoves p) &&
    mem (checked S c (men S)) K == Fast.fastInCheck p.board c &&
    mem (reach (fun _ _ => full) S c real) K == !(fastLegalMoves p).isEmpty &&
    (ep.isNone || mem (passing S c ep) K == real.isSome)

/-! ## Boards chosen to break a careless rule -/

structure Trial where
  name : String
  board : Board
  turn : Color
  ep : Option Square := none

def trials : List Trial := [
  -- A pinned or shielding piece uncovers a line when it moves.
  ⟨"knight shields a file", men_ [(e4, .white, .knight), (e8, .black, .queen),
    (d6, .black, .pawn)], .white, none⟩,
  ⟨"bishop shields a diagonal", men_ [(d4, .black, .bishop), (g7, .black, .pawn),
    (b2, .white, .queen), (f3, .white, .rook)], .black, none⟩,
  ⟨"rook and bishop rays", men_ [(a1, .white, .rook), (c1, .white, .bishop),
    (h8, .black, .rook), (f8, .black, .bishop)], .white, none⟩,
  ⟨"the same for Black", men_ [(a1, .white, .rook), (c1, .white, .bishop),
    (h8, .black, .rook), (f8, .black, .bishop)], .black, none⟩,
  -- Both pawns leave the fifth rank at once and open it.
  ⟨"en passant opens a rank", men_ [(e5, .white, .pawn), (d5, .black, .pawn),
    (h5, .black, .rook)], .white, some d6⟩,
  ⟨"two pawns can take", men_ [(c5, .white, .pawn), (e5, .white, .pawn),
    (d5, .black, .pawn), (b8, .black, .bishop)], .white, some d6⟩,
  ⟨"Black takes en passant", men_ [(d4, .black, .pawn), (e4, .white, .pawn),
    (a4, .white, .queen)], .black, some e3⟩,
  -- Double steps can be blocked by either king.
  ⟨"pawns at home", men_ [(d2, .white, .pawn), (e2, .white, .pawn), (d7, .black, .pawn),
    (e7, .black, .pawn)], .white, none⟩,
  ⟨"promotion and capture", men_ [(b7, .white, .pawn), (a8, .black, .rook),
    (g2, .black, .pawn)], .white, none⟩,
  ⟨"underpromotion for Black", men_ [(g2, .black, .pawn), (h1, .white, .knight),
    (b7, .white, .pawn)], .black, none⟩]

/-! ## A closed cell with a sliding piece

White's rook takes the queen, and Black is left with a king. The pair may
be any one that leaves the file clear and Black out of check. -/

def file : Board := men_ [(a1, .white, .rook), (a8, .black, .queen)]

/-- White to move with neither king between the pieces, and White not
    left in check by the recapture square. -/
def open_ : Nat := diff full (touching [a1, a2, a3, a4, a5, a6, a7, a8] ||| adjacent)

def fileCert : Certificate := .node .leaf (key file .white none) open_ .leaf

set_option maxRecDepth 100000 in
theorem file_ok : check .black fileCert = true := by decide +kernel

/-- One test covers thousands of boards. -/
def size (X : Nat) : Nat := (allKings.filter (mem X ·)).length

#guard size open_ == 2718

theorem file_holds (clock : Nat) (history : List PositionKey) :
    ForcesAtLeastDraw .white
      (defend noKeys .black (bound .black (loneKing .black) fileCert)
        (claimLimit ⟨posOf file (kings h1 h8) .white, clock, history⟩))
      ⟨posOf file (kings h1 h8) .white, clock, history⟩ :=
  defends file_ok (by
    have h : checkStart .black (loneKing .black) fileCert (posOf file (kings h1 h8) .white) 0
        = true := by decide +kernel
    simp only [checkStart, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.le_trans h.1 (Nat.zero_le _), h.2⟩)

/-- info: 'CellTests.file_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_holds

-- White's own king on the file blocks the capture, so the cell must not claim it.
#guard !check .black (.node .leaf (key file .white none)
  (open_ ||| (at_ .white a4 &&& at_ .black h8)) .leaf)
-- Black to move is another matter: the queen escapes.
#guard !check .black (.node fileCert (key file .black none) open_ .leaf)

/-! ## Starts -/

def rule := loneKing .black
def two := Certs.Regions.Cells.TwoPawn.root
def twoStart : Position :=
  posOf (men_ [(d2, .white, .pawn), (d7, .black, .pawn)]) (kings e1 e8) .white

#guard check .black two
#guard checkStart .black rule two twoStart 0
-- The empty certificate passes every local test and proves no start.
#guard check .black .leaf
#guard !checkStart .black rule .leaf twoStart 0
#guard checkStart .black rule .leaf twoStart 150

-- White is mated. A cell that holds the board fails, and so does the start.
def mated : Board := men_ [(b2, .black, .queen)]
#guard mateB .black (posOf mated (kings a1 b3) .white)
def single (S : Board) (K : Kings) (c : Color) : Certificate :=
  .node .leaf (key S c none) (at_ .white (K .white) &&& at_ .black (K .black)) .leaf
#guard !check .black (single mated (kings a1 b3) .white)
#guard !checkStart .black rule (single mated (kings a1 b3) .white)
  (posOf mated (kings a1 b3) .white) 0

-- True stalemate is a hold.
def stuck : Board := men_ [(b3, .black, .queen)]
#guard (fastLegalMoves (posOf stuck (kings a1 e5) .white)).isEmpty
#guard check .black (single stuck (kings a1 e5) .white)
#guard checkStart .black rule (single stuck (kings a1 e5) .white)
  (posOf stuck (kings a1 e5) .white) 0
-- The same queen with a move left for White is not.
#guard !check .black (single stuck (kings h1 e5) .white)

-- A king inside the background, or missing from the board, is not covered.
#guard !check .black (.node .leaf (key (men_ [(b3, .black, .king)]) .white none) 1 .leaf)
#guard !covers .black two { twoStart with board := twoStart.board.set e1 none }
#guard !covers .black two { twoStart with board := twoStart.board.set a1 (some ⟨.white, .king⟩) }

-- Flags with no effect change nothing. A real castling right is not covered.
#guard bound .black rule two { twoStart with castling := .all, enPassant := some d6 } == 0
def rooks : Board := men_ [(h1, .white, .rook), (d7, .black, .pawn)]
#guard bound .black rule (.node .leaf (key rooks .white none) full .leaf)
  { posOf rooks (kings e1 e8) .white with castling := .all } == 150

/-! ## Damage -/

def rows : Tree → List (Nat × Nat) := Tree.toList

-- Two entries for one cell. Both are tested, so a bad one cannot hide.
#guard !check .black (.node two (key stuck .white none) full
  (single stuck (kings a1 e5) .white))

end CellTests

open CellTests

def report (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"Failed: {name}")

/-- Run a list of tests on all threads. -/
def every {α : Type} (l : List α) (f : α → Bool) : Bool :=
  ((l.map fun x => Task.spawn fun _ => f x).all (·.get))

def boardOf? (fen : String) : Option Position := do
  let [cells, turn] := (fen.splitOn " ").take 2 | none
  let mut b := Board.empty
  let mut r := 8
  for row in cells.splitOn "/" do
    r := r - 1
    let mut f := 0
    for ch in row.toList do
      if ch.isDigit then f := f + (ch.toNat - 48)
      else
        let k ← match ch.toLower with
          | 'k' => some PieceKind.king | 'q' => some .queen | 'r' => some .rook
          | 'b' => some .bishop | 'n' => some .knight | 'p' => some .pawn | _ => none
        if h : f < 8 ∧ r < 8 then
          b := b.set ⟨⟨f, h.1⟩, ⟨r, h.2⟩⟩ (some ⟨if ch.isUpper then .white else .black, k⟩)
        f := f + 1
  return ⟨b, if turn == "w" then .white else .black, .none, none⟩

def splitOf? (p : Position) : Option (Board × Kings) := do
  let w ← kingAt p.board .white
  let b ← kingAt p.board .black
  return ((strip p.board (kings w b)).pack, kings w b)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Pass the fixture directory")
  let dir := System.FilePath.mk dir
  -- 1. The set operations against the rules, over every pair of kings.
  let mut boards := 0
  for t in trials do
    let legal := allKings.filter fun K => fits t.board K
    boards := boards + legal.length
    report t.name (every Square.all fun w => (legal.filter (· .white == w)).all fun K =>
      agree t.board K t.turn t.ep)
  IO.println s!"{trials.length} hand-made backgrounds, {boards} boards agree with the rules"
  -- 2. The slider probe. Each row is one board of one background.
  let text ← IO.FS.readFile (dir / "slider.tsv")
  let lines := ((text.replace "\r" "").splitOn "\n").drop 1 |>.filter (· != "")
  let probe (line : String) : Bool := Id.run do
    let raw :: _ := (line.splitOn "\t").drop 3 | return false
    let some k := raw.toNat? | return false
    let p := decode k
    let some (S, K) := splitOf? p | return false
    -- The row itself, then the same background with both kings anywhere on
    -- a sample of squares.
    return agree S K p.sideToMove none && Square.all.all fun s =>
      let J := kings s (K .black)
      let L := kings (K .white) s
      (!fits S J || agree S J p.sideToMove none) && (!fits S L || agree S L p.sideToMove none)
  report "slider probe" (lines.length == 384 && every lines probe)
  IO.println "384 slider rows agree, with either king moved to every free square"
  -- 3. The 21 mixed boards, slipped into an accepted certificate.
  let four := Certs.Regions.Cells.FourPawn.root
  report "FourPawn passes" (check .black four)
  let csv ← IO.FS.readFile (dir / "mixed-pawns.csv")
  let mixed := (((csv.replace "\r" "").splitOn "\n").drop 1).filter (· != "")
  report "21 triples" (mixed.length == 21)
  let slip (line : String) : Bool := Id.run do
    let [a, b, m, _, _] := line.splitOn "," | return false
    let some pa := boardOf? a | return false
    let some pb := boardOf? b | return false
    let some pm := boardOf? m | return false
    let add (l : List (Nat × Nat)) (p : Position) : List (Nat × Nat) := Id.run do
      let some (S, K) := splitOf? p | return l
      let k := key S p.sideToMove none
      let one := at_ .white (K .white) &&& at_ .black (K .black)
      match l.find? (·.1 == k) with
      | some (_, X) => return (k, X ||| one) :: l.filter (·.1 != k)
      | none => return (k, one) :: l
    let start := rows four
    -- The mixed board fails alone, beside the proof, and beside both safe boards.
    return bound .black rule four pm != 0 &&
      !check .black (Tree.ofList (add [] pm)) && !check .black (Tree.ofList (add start pm)) &&
      !check .black (Tree.ofList (add (add (add start pa) pb) pm))
  report "mixed boards rejected" (every mixed slip)
  IO.println "21 mixed boards rejected, alone and beside accepted cells"
  -- 4. Accepted cells against the concrete local test, board by board.
  for (name, t) in [("TwoPawn", two), ("Adjacent", Certs.Regions.Cells.Adjacent.root),
      ("FourPawn", four)] do
    let hi := bound .black rule t
    let all := (rows t).flatMap fun (k, X) =>
      (allKings.filter (mem X ·)).map fun K =>
        let p := decode k
        posOf p.board K p.sideToMove p.enPassant
    report name (every all fun p => upperB .black hi p && hi p == 0)
    IO.println s!"{name}: {all.length} boards pass the concrete test"
  -- 5. Damage.
  for (name, t) in [("TwoPawn", two), ("Adjacent", Certs.Regions.Cells.Adjacent.root)] do
    let l := rows t
    let removed := (l.filter fun x => !check .black (Tree.ofList (l.filter (· != x)))).length
    report s!"{name} needs its cells" (removed + 1 >= l.length)
    let wider := (l.filter fun (k, X) =>
      let S := (decode k).board
      let more := allKings.find? fun K => fits S K && !mem X K &&
        !check .black (Tree.ofList ((k, X ||| (at_ .white (K .white) &&& at_ .black (K .black)))
          :: l.filter (·.1 != k)))
      more.isSome).length
    report s!"{name} rejects a pair too many" (wider == l.length)
    IO.println s!"{name}: {removed} of {l.length} cells are needed by others, \
      and each of {wider} rejects an added pair"
