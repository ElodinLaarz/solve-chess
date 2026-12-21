import SolveChess.OpeningCertificate
import SolveChess.FastMoves
import SolveChess.TableIndex

/-! # Forward search for a finite certificate

Search one obligation at a time. To force a win we need one attacking
move and every defensive reply. To refute it we need one defensive
move and every attacking reply. In both cases one unresolved required
reply leaves the parent unresolved. Only the final tables are trusted
after checking them with `OpeningCertificate.check`.
-/

namespace SolveChess.Forward

open Bounds Frozen

inductive Goal where
  | win
  | hold
  deriving BEq, Repr

/-- A row described by moves from the target position, for kernel replay. -/
structure Row where
  path : List Move
  bound : Nat

def Row.entry (p : Position) (r : Row) : Entry :=
  ⟨r.path.foldl applyMove p, r.bound⟩

def table (p : Position) (rows : List Row) : Table :=
  Table.ofList (rows.map (Row.entry p))

/-- Expose the rows before kernel evaluation so a large attack can be
    checked in separate reductions while retaining the complete index. -/
theorem checkWin {s : GameState} {c : Color} {rows : List Row}
    (root : (decide (s.halfMoveClock < (table s.position rows).lower s.position) &&
      OpeningCertificate.once s) = true)
    (all : (rows.map (Row.entry s.position)).all (fun e =>
      (table s.position rows).shows e &&
      decide (LowerOK noKeys c (table s.position rows).lower e.position)) = true) :
    (OpeningCertificate.win c (table s.position rows)).check s = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨root, ?_⟩
  unfold Table.checkLower
  change (rows.map (Row.entry s.position)).toArray.toList.all _ = true
  rwa [List.toList_toArray]

/-- Replay a named list of attack rows one at a time. -/
macro "checkAttack " rows:ident : tactic =>
  `(tactic| (
    apply Forward.checkWin
    · as_aux_lemma => decide +kernel
    unfold $rows
    simp only [List.map_cons, List.map_nil, List.all_cons, Bool.and_eq_true]
    repeat' first | apply And.intro | as_aux_lemma => decide +kernel))

/-- Use a hash only to locate possible transpositions. Even different keys
    with colliding hashes get separate entries. Keep the strongest claim
    for each key. The winning witness for the largest lower bound still
    works when a child bound increases. The upper case is dual. -/
def combine (goal : Goal) (p : Position) (rows : List Row) : List Row := Id.run do
  let mut index : Std.HashMap UInt64 (List Nat) := {}
  let mut out : Array (Row × PositionKey) := #[]
  for r in rows do
    let key := positionKey (r.entry p).position
    let h := keyHash key
    let bucket := index.getD h []
    match bucket.find? (fun i => out[i]?.any (fun pair => sameKey pair.2 key)) with
    | none =>
      index := index.insert h (out.size :: bucket)
      out := out.push (r, key)
    | some i =>
      if hi : i < out.size then
        let old := out[i].1.bound
        if (if goal == .win then old < r.bound else r.bound < old) then
          out := out.set i (r, key)
  return out.toList.map Prod.fst

private def next (p : Position) (m : Move) : Position :=
  let q := applyMove p m
  { q with board := q.board.pack }

private def checked (p : Position) : Bool :=
  Fast.fastInCheck p.board p.sideToMove

/-- In a defense a return to an ancestor with at least as much elapsed
    time can reuse its upper bound. The checker will require the ancestor
    itself to discharge the obligation. A win cannot borrow this way. -/
private def returnsTo (p : Position) (k : Nat) (ancestors : List Entry) : Bool :=
  ancestors.any fun e => e.bound ≤ k && sameKey (positionKey e.position) (positionKey p)

/-- The state is the remaining node budget. A successful call contributes
    the rows required by its parent. A mating child is checked directly by
    the parent. A nonmating child at clock 100 allows a claim on the move
    or immediately afterwards, even when the new player could win. -/
private def visit (goal : Goal) (c : Color) (prior : Option Upper) (p : Position) (k : Nat)
    (rev : List Move) (ancestors : List Entry) (depth : Nat) :
    StateM Nat (Option (List Row)) := do
  let left ← get
  if left == 0 then return none
  set (left - 1)
  let win := goal == .win
  let ours := p.sideToMove == c
  -- With one ply left on the defender's turn only a mate already
  -- on the board can prove an attack. A legal reply returns the turn.
  -- At a covered position the old defense supplies the continuation.
  -- Check for mate even there. No earlier defense can justify a win.
  let covered := !win && prior.any fun hi => decide (hi p ≤ k)
  if covered || (!rev.isEmpty && k ≥ 100) || (win && (depth == 0 || (!ours && depth == 1))) then
    let mate := !ours && checked p && (fastLegalMoves p).isEmpty
    if mate then
      if !win then return none
      return some (if rev.isEmpty then [⟨[], k + 1⟩] else [])
    if !win then return some []
    return none
  let moves := fastLegalMoves p
  let row : Row := ⟨rev.reverse, if win then k + 1 else k⟩
  if moves.isEmpty then
    let mate := !ours && checked p
    if mate != win then return none
    return some (if mate && !rev.isEmpty then [] else [row])
  if k ≥ 150 || (!ours && k ≥ 100) || decide (OnlyNonAdjacentKings p.board) then
    return if win then none else some [row]
  if !win && returnsTo p k ancestors then return some []
  match depth with
  | 0 => return none
  | d + 1 =>
    let choose := ours == win
    let history := if win then [] else ⟨p, k⟩ :: ancestors
    let mut rows := []
    for m in moves do
      if (← get) == 0 then return none
      let q := if win && d ≤ 1 then applyMove p m else next p m
      let result ← visit goal c prior q (tick p k m) (m :: rev) history d
      match result with
      | none => if !choose then return none
      | some children =>
        if choose then return some (row :: children)
        rows := children ++ rows
    return if choose then none else some (row :: rows)

structure Attempt where
  visited : Nat
  rows : Option (List Row)

def search (goal : Goal) (c : Color) (s : GameState) (depth budget : Nat) : Attempt :=
  let (rows, left) := (visit goal c none s.position s.halfMoveClock [] [] depth).run budget
  ⟨budget - left, rows.map (combine goal s.position)⟩

/-- Search for the missing rows above a previously proved defense.
    These rows still need a joint check with the supplied bound. -/
def searchWith (c : Color) (prior : Upper) (s : GameState) (depth budget : Nat) : Attempt :=
  let (rows, left) := (visit .hold c (some prior) s.position s.halfMoveClock [] [] depth).run budget
  ⟨budget - left, rows.map (combine .hold s.position)⟩

/-- An unchecked candidate must pass the independent checker at the
    original state. A single defense is never enough to submit a draw. -/
def candidate (s : GameState) (depth budget : Nat) : Option OpeningCertificate := do
  let run := fun goal c => ((search goal c s depth budget).rows.map (table s.position))
  if let some w := run .win .white then return .win .white w
  if let some b := run .win .black then return .win .black b
  let w ← run .hold .white
  let b ← run .hold .black
  return .draw w b

def solve (depth budget : Nat) : Option WeakSolution := do
  let a ← candidate initialState depth budget
  if ok : a.check initialState = true then return a.solve ok
  none

end SolveChess.Forward
