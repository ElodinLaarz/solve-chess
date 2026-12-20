import Loop
import SolveChess.Reflect.OpeningIO
import SolveChess.Reflect.Responses

/-! # Supply the four answers to the existing opening reduction -/

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split.Develop SolveChess.Reflect.Split.Develop.OpeningReplay

namespace SolveChess.Loop

#guard parts.map (·.rows.size) == [8, 7, 24, 19, 197, 172, 9, 8]
#guard ((parts.flatMap (·.rows.toList)).map Prod.fst).eraseDups.length == 444

def proved : Defense :=
  ⟨Replay.Part.bound parts, Replay.Part.respects _, Replay.Part.closed tested joined⟩

/-- An answer to the smaller table restores the original obligations.
    The retained rows keep their original clocks. -/
def remaining (src : Table) : Table :=
  Table.hashed (src.entries.filter fun e => decide (e.bound < proved.bound e.position))

def reduce (src : Table) : Responses.Reduction src (remaining src) := by
  intro d done
  refine ⟨merge proved d, List.all_eq_true.mpr ?_⟩
  intro e mem
  apply decide_eq_true
  by_cases paid : proved.bound e.position ≤ e.bound
  · exact Nat.le_trans (Nat.min_le_left _ _) paid
  have kept : e ∈ (remaining src).entries.toList := by
    rw [Array.mem_toList_iff]
    exact Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp mem, decide_eq_true (Nat.lt_of_not_ge paid)⟩
  exact Nat.le_trans (Nat.min_le_right _ _)
    (of_decide_eq_true (List.all_eq_true.mp done e kept))

/-- info: 'SolveChess.Loop.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduce

def row (x : Replay.Part.Site) : String :=
  toString x.clock ++ "\t" ++ String.intercalate " " (x.direct.map uci)

end SolveChess.Loop

open SolveChess.Loop

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "Expected input and output paths")
  let rows ← IO.FS.lines src
  let targets := sites.map row
  unless targets.eraseDups.length == sites.length do
    throw (IO.userError "Duplicate opening lines")
  let mut seen := []
  let mut removed := #[]
  let mut keep := #[]
  for line in rows do
    if targets.contains line then
      if seen.contains line then throw (IO.userError "Duplicate request")
      let [clock, path] := line.splitOn "\t" | throw (IO.userError "Missing clock")
      let e ← readRow clock path (pair := some 4)
      removed := removed.push e
      seen := line :: seen
    else
      keep := keep.push line
  unless seen.length == sites.length do throw (IO.userError "Missing request or wrong clock")
  unless (remaining (Table.hashed removed)).entries.isEmpty do
    throw (IO.userError "Insufficient clock")
  IO.FS.withFile dst .write fun out => do
    for line in keep do out.putStrLn line
  IO.println s!"Discharged {seen.length} of {rows.size} requests, {keep.size} remain"
