import SolveChess.Reflect.CheckRun
import SolveChess.Reflect.CircuitResult
import SolveChess.Reflect.OpeningIO

/-! # Read checking trees and the opposing escape trees

Branches are encoded in preorder. A number gives the number of move
pairs with subtrees. A checking tree ends with "mate" or "back". An
escape tree ends with 0, which requires that no legal check remains.
-/

namespace SolveChess.Reflect.Split.Develop.CheckIO

open Bounds Horizon OpeningIO

/-- Decode UCI notation. Legality is checked against the actual position. -/
def readMove (s : String) : IO Move := do
  let a :: b :: c :: d :: rest := s.toList | throw (IO.userError "Short move")
  let coord (base ch : Char) : IO (Fin 8) := do
    if h : base ≤ ch ∧ ch.toNat - base.toNat < 8 then return ⟨_, h.2⟩
    throw (IO.userError s!"Bad coordinate in {s}")
  let promotion ← match rest with
    | [] => pure none
    | ['q'] => pure (some PromotionPiece.queen)
    | ['r'] => pure (some PromotionPiece.rook)
    | ['b'] => pure (some PromotionPiece.bishop)
    | ['n'] => pure (some PromotionPiece.knight)
    | _ => throw (IO.userError s!"Bad promotion in {s}")
  return ⟨⟨← coord 'a' a, ← coord '1' b⟩, ⟨← coord 'a' c, ← coord '1' d⟩, promotion⟩

/-- Replay both opening orders at the requested clock. A bound that
    covers all histories also works after a repeated position. This
    check alone gives no freshness or reachability guarantee. -/
def pairedRequest (clock path : String) : IO Entry := do
  let words := path.splitOn " "
  let first :: jumpMove :: tail ← words.mapM CheckIO.readMove | throw (IO.userError "Short line")
  let direct := directLine 4 first tail
  let other := splitLine 4 first tail
  let s := endOf direct
  let t := endOf other
  unless jumpMove == jump 4 && Queen.legalFast initialState direct &&
      Queen.legalFast initialState other && clock.toNat? == some s.halfMoveClock &&
      t.halfMoveClock == s.halfMoveClock &&
      sameKey (positionKey (Reflect.pos t.position)) (positionKey s.position) do
    throw (IO.userError s!"Unpaired request at {path}")
  return ⟨{s.position with board := s.position.board.pack}, s.halfMoveClock⟩

private def parse {α : Type} (fork : List (Move × Move × α) → α)
    (tip : String → Option α) : Nat → List String → IO (α × List String)
  | 0, _ => throw (IO.userError "Tree too deep")
  | _+1, [] => throw (IO.userError "Missing branch")
  | fuel+1, tag :: rest => do
    if let some t := tip tag then return (t, rest)
    let some n := tag.toNat? | throw (IO.userError s!"Bad branch count {tag}")
    let mut words := rest
    let mut edges := []
    for _ in [:n] do
      let a :: d :: more := words | throw (IO.userError "Missing moves")
      let (t, next) ← parse fork tip fuel more
      edges := (← readMove a, ← readMove d, t) :: edges
      words := next
    return (fork edges.reverse, words)

def readPlans (file : String) : IO (List Circuit.Plan) := do
  let mut plans := #[]
  for row in ← IO.FS.lines file do
    let [line,first,num,live,tree] := row.splitOn "\t" | throw (IO.userError "Bad checking row")
    let some n := num.toNat? | throw (IO.userError "Missing depth")
    let a :: jumpMove :: tail ← (line.splitOn " ").mapM readMove | throw (IO.userError "Short line")
    unless tail.length == 7 && jumpMove == jump 4 do throw (IO.userError "Expected fifth attack")
    let tip := fun s => match s with
      | "mate" => some Circuit.Tree.mate
      | "back" => some Circuit.Tree.back
      | _ => none
    let (t, []) ← parse Circuit.Tree.fork tip (n+1) (tree.splitOn " ") |
      throw (IO.userError "Unused checking moves")
    -- The entering check can itself be mate, with an empty witness.
    let witness ← if live.isEmpty then pure [] else (live.splitOn " ").mapM readMove
    plans := plans.push (⟨a, tail ++ [← readMove first], witness, n, t⟩ : Circuit.Plan)
  if plans.isEmpty then throw (IO.userError "No checking trees")
  unless plans.all CheckRun.starts do throw (IO.userError "Invalid entry into a checking tree")
  return plans.toList

abbrev Escapes := Std.HashMap Nat (Nat × Nat)

def readEscapes (file : String) : IO Escapes := do
  let mut cache : Std.HashMap String Entry := {}
  let mut seen : Escapes := {}
  let mut longest := 0
  let input ← IO.FS.Handle.mk file .read
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let [clock,line,num,tree] := row.trimAscii.toString.splitOn "\t" |
      throw (IO.userError "Bad escape row")
    let some n := num.toNat? | throw (IO.userError "Missing deadline")
    let some k := clock.toNat? | throw (IO.userError "Missing clock")
    let ms := line.splitOn " "
    unless ms.length == 9 && n ≤ 17 do throw (IO.userError "Bad escape path or deadline")
    let path := String.intercalate " " (ms.take 8)
    let e ← match cache[path]? with
      | some e => pure e
      | none => do
        let moves ← (ms.take 8).mapM readMove
        let start := endOf moves
        let e ← readRow (toString start.halfMoveClock) path (pair := some 4)
        pure e
    cache := cache.insert path e
    let a ← readMove ms.getLast!
    unless okMove e.position a && Frozen.tick e.position e.bound a == k do
      throw (IO.userError s!"Bad attack at {line}")
    let p := applyMove e.position a
    let key := Replay.code p
    let (t, []) ← parse Block.Tree.fork (fun _ => none) n (tree.splitOn " ") |
      throw (IO.userError "Unused escape moves")
    unless !seen.contains key && CheckRun.stops n p t do
      throw (IO.userError s!"Duplicate key or failed escape at {line}")
    seen := seen.insert key (k,n)
    longest := max longest n
  IO.println s!"{seen.size} escape trees checked, longest deadline {longest}"
  return seen

end SolveChess.Reflect.Split.Develop.CheckIO
