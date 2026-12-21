import SolveChess.Reflect.Sixth

/-! # Checking several forced lines against shared requests

A request gives both move orders. Every branch contains a local table
with its group's permitted external keys. A defense for the targets can be
merged with every checked table, giving one defense for the whole batch.
-/

namespace SolveChess.Reflect.Split.Develop.Converge

open Bounds Horizon Frozen OpeningReplay

structure Request where
  first : Move
  tail : List Move
  clock : Nat

def Request.direct (x : Request) := directLine 4 x.first x.tail
def Request.other (x : Request) := splitLine 4 x.first x.tail
def Request.entry (x : Request) : Entry := ⟨(endOf x.direct).position,x.clock⟩

def Request.check (x : Request) : Bool :=
  let a := endOf x.direct
  let b := endOf x.other
  Queen.legalFast initialState x.direct && Queen.legalFast initialState x.other &&
    a.position.sideToMove == .black && a.halfMoveClock == x.clock && b.halfMoveClock == x.clock &&
    sameKey (positionKey (pos b.position)) (positionKey a.position)

structure Branch where
  root : Request
  reply : Move
  paths : List (List Move)

def Branch.rows (b : Branch) : Table :=
  let s := endOf b.root.direct
  let entries := b.paths.map fun ms =>
    let t := ms.foldl stepState s
    (⟨t.position,t.halfMoveClock⟩ : Entry)
  Table.ofList (b.root.entry :: entries)

def blank : Defense := ⟨fun _ => 150, fun _ _ _ => rfl, fun _ => .inl (Nat.le_refl _)⟩

def Branch.check (xs : List Request) (b : Branch) : Bool :=
  b.root.check && okMove b.root.entry.position b.reply &&
    okMove (endOf b.root.other).position (move b.reply) &&
    Responses.check blank b.rows (Table.ofList (xs.map Request.entry))

structure Group where
  goals : List Request
  branches : List Branch

def Group.check (g : Group) := g.goals.all Request.check && g.branches.all (Branch.check g.goals)

structure Verified where
  group : Group
  pass : group.check = true

end SolveChess.Reflect.Split.Develop.Converge
