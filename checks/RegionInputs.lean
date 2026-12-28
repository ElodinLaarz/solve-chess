import SolveChess.Regions.Input
import Lean.Data.Json

/-! # The benchmark inputs, checked against Lean's rules

    lake env lean -DwarningAsError=true --run checks/RegionInputs.lean benchmarks/regions

The run tests every row with compiled code and requires damaged copies to
fail. A run credits nothing. A scored defense needs `lineOK_sound` or
`pairOK_sound` with a kernel proof of the test, as in the example below.
-/

open SolveChess SolveChess.Regions SolveChess.Replay Lean

namespace RegionInputs

def pieceChar (p : Piece) : Char :=
  let c := match p.kind with
    | .king => 'k' | .queen => 'q' | .rook => 'r' | .bishop => 'b' | .knight => 'n' | .pawn => 'p'
  if p.color == .white then c.toUpper else c

/-- The board and turn fields of a FEN. -/
def fen (p : Position) : String :=
  let row (r : Fin 8) : String := Id.run do
    let mut out := ""
    let mut gap := 0
    for f in List.finRange 8 do
      match p.board ⟨f, r⟩ with
      | none => gap := gap + 1
      | some x =>
        if gap > 0 then out := out ++ toString gap
        gap := 0
        out := out.push (pieceChar x)
    if gap > 0 then out := out ++ toString gap
    return out
  "/".intercalate ((List.finRange 8).reverse.map row) ++
    (if p.sideToMove == .white then " w" else " b")

structure Row where
  id : String
  dev : Bool
  line : List Move
  direct : Option (List Move)
  witness : List Move
  clock : Nat
  board : String

def field (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

def moves (text : String) : Except String (List Move) :=
  match line? text with
  | some ms => .ok ms
  | none => .error s!"Unreadable moves {text}"

def read (text : String) : Except String Row := do
  let j ← Json.parse text
  let fenText ← field j "fen"
  let parts := fenText.splitOn " "
  let some clock := (parts[4]?).bind String.toNat? | throw "No clock in the FEN"
  let direct ← match field j "direct" with
    | .ok t => some <$> moves t
    | .error _ => pure none
  let split ← field j "split"
  unless split == "dev" || split == "test" do throw s!"Unknown split {split}"
  return { id := ← field j "id", dev := split == "dev", line := ← moves (← field j "prefix"),
           direct, witness := ← moves (← field j "witness"), clock,
           board := " ".intercalate (parts.take 2) }

def Row.ok (r : Row) : Bool :=
  (r.line ++ r.witness).all (fun m => unpackMove (packMove m) == m) && fen (endOf r.line).position == r.board &&
    match r.direct with
    | none => lineOK r.line r.witness r.clock
    | some d => pairOK r.line d r.witness r.clock

/-- Each change must break the row. -/
def Row.damaged (r : Row) : List (String × Row) :=
  let swap := fun (ms : List Move) => ms.map reflectMove
  [("prefix", { r with line := r.line.dropLast }),
   ("illegal move", { r with line := swap r.line }),
   ("clock", { r with clock := r.clock + 1 }),
   ("mate witness", { r with witness := r.witness.dropLast }),
   ("empty witness", { r with witness := [] })] ++
  match r.direct with
  | none => []
  | some d => [("reflection", { r with direct := some (swap d) }),
      ("direct line", { r with direct := some d.dropLast })]

/-! ## A kernel proof for one development row -/

section
open SolveChess.Square

/-- Row `book-c2c3-0`. -/
def split : List Move := [1292, 2738, 1812, 2107, 1153, 2868, 1923, 3390, 222, 1184, 1163, 4031].map unpackMove
def direct : List Move := [1162, 2356, 1539, 2745, 1292, 2491, 774, 3814, 2712, 2739, 391].map unpackMove
def witness : List Move := [3267, 3321, 1669, 2096, 346, 2551, 196, 2486, 771, 2996, 1544, 1902, 1356, 2355, 1429, 2023].map unpackMove

theorem example_ok : pairOK split direct witness 1 = true := by decide +kernel

example : ReachableState (endOf split) ∧ Ongoing (endOf split) := by
  have h := (pairOK_sound example_ok).1
  exact ⟨h.1, h.2.1⟩

/-- info: 'RegionInputs.example_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms example_ok
end

-- The numbers above are the moves of that row.
#guard some split == line? "e2e3 c7c6 e3e4 d8a5 b1c3 e7e6 d1g4 g8e7 g4d1 a5c3 d2c3 h8g8"
#guard some direct == line? "c2c3 e7e5 d1a4 b8c6 e2e3 d8g5 g1e2 g5d8 a4c6 d7c6 h1g1"

end RegionInputs

open RegionInputs

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Pass the fixture directory")
  for (name, book) in [("opening", true), ("endings", false)] do
    let text ← IO.FS.readFile (System.FilePath.mk dir / s!"{name}.jsonl")
    let rows ← IO.ofExcept (((text.splitOn "\n").filter (· ≠ "")).mapM read)
    unless rows.length == 120 && (rows.filter (·.dev)).length == 20 do
      throw (IO.userError s!"{name}: expected 20 development and 100 held-out rows")
    unless (rows.map (·.id)).eraseDups.length == 120 do throw (IO.userError s!"{name}: repeated ID")
    let mut rejected := 0
    let mut keys : List Nat := []
    let work := rows.map fun r => (r, Task.spawn fun _ =>
      (r.ok, code (endOf r.line).position, if r.dev then r.damaged.map fun (w, b) => (w, b.ok) else []))
    for (r, result) in work do
      let (ok, key, damaged) := result.get
      unless r.direct.isSome == book do throw (IO.userError s!"{r.id}: wrong kind of row")
      unless ok do throw (IO.userError s!"{r.id}: rejected")
      keys := key :: keys
      for (what, accepted) in damaged do
        if accepted then throw (IO.userError s!"{r.id}: accepted a damaged {what}")
        rejected := rejected + 1
    unless keys.eraseDups.length == 120 do throw (IO.userError s!"{name}: repeated target")
    IO.println s!"{name}: 120 rows accepted, {rejected} damaged rows rejected"
