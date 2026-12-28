import SolveChess.Replay

/-! Cross-check the TSV against Lean's concrete rules. This executable audits inputs only. -/

open SolveChess SolveChess.Replay

namespace SliderAudit

def name (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

def uci (m : Move) : String :=
  name m.fromSq ++ name m.toSq ++ match m.promotion with
  | none => ""
  | some .queen => "q"
  | some .rook => "r"
  | some .bishop => "b"
  | some .knight => "n"

def hex (s : String) : Option Nat :=
  s.toList.foldlM (fun n c => do
    let i ← "0123456789abcdef".toList.idxOf? c
    return 16*n + i) 0

def valid (line : String) : Bool := Id.run do
  let [count, turn, blocked, raw, mask, moves] := line.splitOn "\t" | return false
  let some k := raw.toNat? | return false
  let some attacks := hex mask | return false
  let p := decode k
  let queen : Piece := ⟨.white, .queen⟩
  let [q] := Square.all.filter (fun s => p.board s == some queen) | return false
  let occupied := Square.all.filter (fun s => (p.board s).isSome)
  if code p != k || count != toString occupied.length then return false
  if turn != (if p.sideToMove == .white then "w" else "b") then return false
  let hasBlocker := occupied.any fun s =>
    s != q && decide (PieceAttacks Board.empty queen q s) &&
      !decide (PieceAttacks p.board queen q s)
  if blocked != (if hasBlocker then "1" else "0") then return false
  if !(Square.all.all fun s =>
      decide (PieceAttacks p.board queen q s) == attacks.testBit (8*s.rank.val + s.file.val)) then
    return false
  let actual := (fastLegalMoves p).map uci
  return !actual.isEmpty && actual.mergeSort == moves.splitOn " "

end SliderAudit

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Pass the path to slider.tsv")
  let text ← IO.FS.readFile path
  let rows := ((text.replace "\r" "").trimAscii.toString.splitOn "\n").drop 1
  unless rows.length == 384 do throw (IO.userError "Wrong row count")
  for row in rows do
    unless SliderAudit.valid row do throw (IO.userError s!"Disagreement on {row}")
  IO.println "Lean agreed on 384 keys, queen attack sets and legal move lists."
