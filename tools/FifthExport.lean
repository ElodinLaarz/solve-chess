import SolveChess.Fifth.Join
import SolveChess.Horizon.Cuts

/-! Export one row per position key at each of the last two
    decisions of the fifth-turn policy. Run with
    `lake env lean --run tools/FifthExport.lean` after building
    SolveChess.Fifth.Join and SolveChess.Horizon.Cuts. -/

open SolveChess SolveChess.Horizon SolveChess.Bounds SolveChess.Forward

private def square (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

private def name (m : Move) : String :=
  let suffix := match m.promotion with
    | none => ""
    | some .queen => "q"
    | some .rook => "r"
    | some .bishop => "b"
    | some .knight => "n"
  square m.fromSq ++ square m.toSq ++ suffix

private def line (r : Row) : String := String.intercalate " " (r.path.map name)

def runCase (c : Color) (n : Nat) : IO Unit := do
  let side := if c = .white then "White" else "Black"
  let third := combine .hold initialPosition (paths c Shelter.start n initialState)
  let mut out := #[]
  for r in third do
    let s := r.path.foldl stepState initialState
    let m := Fifth.chooseThird c s.position
    unless Fifth.afterThree c s.position m do throw (IO.userError s!"Bad reply after {line r}")
    IO.println s!"third\t{side}\t{r.bound}\t{line r}\t{name m}"
    let t := stepState s m
    for a in fastLegalMoves t.position do
      out := out.push (⟨r.path ++ [m, a], (stepState t a).halfMoveClock⟩ : Row)
  let fourth := combine .hold initialPosition out.toList
  for r in fourth do
    let p := (r.entry initialPosition).position
    let m := Fifth.chooseFourth c p
    unless (Shelter.matchesBoard c p.board && m == Shelter.flank c && okMove p m) ||
        Fifth.survives p m do
      throw (IO.userError s!"Bad fourth reply after {line r}")
    IO.println s!"fourth\t{side}\t{r.bound}\t{line r}\t{name m}"

def main : IO Unit := do
  runCase .white 5
  runCase .black 6
