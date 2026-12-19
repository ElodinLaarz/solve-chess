import Endings
import SolveChess.PawnDefense

/-! Compare the full set of rows in the kernel proof with a fresh
    `endings P --rows` export in `.lake/pawn-rows.tsv`. This is a reproduction
    test. The proof itself reads no external data. -/

open SolveChess

#eval show IO Unit from do
  let input ← IO.FS.readFile ".lake/pawn-rows.tsv"
  let tag := "row\tWhite\t" ++ Endings.fen PawnDefense.root ++ "\t"
  let actual := (input.replace "\r" "" |>.splitOn "\n").filter (·.startsWith tag)
  let expected := PawnDefense.entries.map fun e =>
    tag ++ Endings.fen e.position ++ "\t" ++ toString e.bound
  unless actual.mergeSort == expected.mergeSort do
    throw (IO.userError s!"Expected the extracted defense ({expected.length} rows), read {actual.length}")
  IO.println s!"Matched all {actual.length} extracted rows."
