import SolveChess.Reflect.CheckIO

/-! Emit a balanced replay tree for the independent defenses with loops. -/
open SolveChess SolveChess.Replay SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private def render (keys : Array Nat) (start : Nat) : Nat → String
  | 0 => ".leaf"
  | n+1 =>
    let m := start + n / 2
    let left := render keys start (n / 2)
    let right := render keys (m + 1) (n - n / 2)
    "(.node " ++ left ++ "\n  " ++ toString keys[m]! ++ " 0 " ++ right ++ ")"
termination_by size => size
decreasing_by all_goals omega

-- Keep each kernel reduction small. The tree is balanced, so six
-- levels of splits leave at most two keys per remaining subtree here.
private def proof (pad : String) : Nat → String
  | 0 => "as_aux_lemma => decide +kernel\n"
  | n+1 =>
    let sub := proof (pad ++ "  ") n
    "apply Tree.all_node\n" ++ pad ++ "· " ++ sub ++
      pad ++ "· as_aux_lemma => decide +kernel\n" ++ pad ++ "· " ++ sub

def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "Usage: FamilyExport.lean INPUT OUTPUT")
  let mut keys : Std.HashSet Nat := {}
  let mut roots : Std.HashSet Nat := {}
  for path in ← IO.FS.lines input do
    let ms ← (path.splitOn " ").mapM CheckIO.readMove
    unless ms.length ≥ 10 && ms.length % 2 == 0 do throw (IO.userError "Bad path")
    let p := endOf ms.dropLast
    let q := endOf ms
    let k := code p.position
    keys := (keys.insert k).insert (code q.position)
    for a in fastLegalMoves q.position do
      keys := keys.insert (code (applyMove q.position a))
    if ms.length == 10 then roots := roots.insert k
  let ordered := keys.toArray.qsort (· < ·)
  IO.println s!"Exporting {roots.size} starts from {ordered.size} keys"
  unless roots.size == 22 && ordered.size == 187 do throw (IO.userError "Wrong number of independent defenses")
  let text := "import SolveChess.Reflect.OpeningReplay

namespace SolveChess.Reflect.Split.Develop.OpeningReplay.Family
open Bounds Frozen Replay

set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def empty : Defense := ⟨noRule, noRule_respects, noRule_ok .white⟩
def tree : Tree :=\n  " ++ render ordered 0 ordered.size ++ "

theorem checked : passes empty tree = true := by
  unfold passes
  " ++ proof "  " 6 ++ "
def defense : Defense := extend empty tree checked

end SolveChess.Reflect.Split.Develop.OpeningReplay.Family
"
  IO.FS.writeFile output text
