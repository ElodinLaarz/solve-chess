import SolveChess.MaterialDraw
import SolveChess.FastMoves
import SolveChess.TableIndex

/-! # Shrink a defense with zero upper bounds

Try withdrawing one row at a time. A lost reply removes its parent
immediately on the attacker's turn. On the defender's turn the parent
survives as long as another reply works. Discard a trial if the target
falls out. These are heuristics for proposing a table. Recheck the
result independently with `Table.holds` before using it.
-/

namespace SolveChess.Bounds.Prune

/-- Remaining support, and reverse edges for loss propagation.
    Zero support means the row has been withdrawn. -/
structure Graph where
  support : Array Nat
  parents : Array (List Nat)

def graph (c : Color) (t : Table) : Graph := Id.run do
  let mut support := #[]
  let mut parents : Array (List Nat) := Array.replicate t.entries.size []
  for h : i in [0:t.entries.size] do
    let p := t.entries[i].position
    let moves := fastLegalMoves p
    let mut choices := 0
    for m in moves do
      let q := applyMove p m
      if materialBound c q == 0 then
        choices := choices + 1
      else if t.find? q == some 0 then
        if let some j := t.slot (positionKey q) then
          choices := choices + 1
          parents := parents.modify j (i :: ·)
    -- A terminal row has no dependencies. At an attacking node
    -- support falls to zero on the very first broken dependency.
    support := support.push (if p.sideToMove == c || moves.isEmpty then 1 else choices)
  return ⟨support, parents⟩

/-- Removing a row can remove a whole cycle. Restore everything on a
    failed trial, including decrements at nodes that stayed active. -/
def trim (g : Graph) (root : Nat) (order : Array Nat) : Array Nat := Id.run do
  let mut counts := g.support
  if root ≥ counts.size || g.parents.size != counts.size then return g.support
  for i in order do
    if i ≥ counts.size || i == root || counts[i]! == 0 then continue
    let mut stack := #[i]
    let mut undo := #[(i, counts[i]!)]
    counts := counts.set! i 0
    while !stack.isEmpty && counts[root]! != 0 do
      let j := stack.back!
      stack := stack.pop
      for k in g.parents[j]! do
        if k ≥ counts.size then return g.support
        let n := counts[k]!
        if n == 0 then continue
        undo := undo.push (k, n)
        counts := counts.set! k (n - 1)
        if n == 1 then stack := stack.push k
    if counts[root]! == 0 then
      for (k, n) in undo.reverse do counts := counts.set! k n
  return counts

/-- Deterministic permutations make experiments reproducible. -/
private def shuffle (indices : Array Nat) (seed : UInt64) : Array Nat := Id.run do
  let mut order := indices
  let mut x := seed + 1
  for i in [1:indices.size] do
    x := x * 6364136223846793005 + 1442695040888963407
    let j := (x >>> 16).toNat % (i + 1)
    order := order.swapIfInBounds i j
  return order

/-- The input is an already checked, indexed, all-zero certificate.
    No trial changes the original table or gets to redefine the target. -/
def smaller (c : Color) (p : Position) (t : Table) (trials : Nat) : Table := Id.run do
  if t.find? p != some 0 then return t
  let some root := t.slot (positionKey p) | return t
  if root ≥ t.entries.size || !t.entries.all (·.bound == 0) then return t
  let g := graph c t
  let indices := Array.range t.entries.size
  let mut best := t.entries
  for i in [0:trials] do
    let order := match i with
      | 0 => indices.reverse
      | 1 => indices
      | n => shuffle indices n.toUInt64
    let counts := trim g root order
    let keep := t.entries.zipIdx.filterMap fun (e, j) =>
      if counts[j]! > 0 then some e else none
    if keep.size < best.size then best := keep
  return Table.hashed best

end SolveChess.Bounds.Prune
