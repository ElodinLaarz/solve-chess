import SolveChess.Simulation.WrongBishop
import SolveChess.Replay

/-! # Tests of the harder-game transfer

    lake env lean -DwarningAsError=true checks/Simulation.lean
    lake exe simulationTests

The first command checks examples and the mistakes a model may not make.
The second compares the corner defense with the ordinary rules for every
placement of the kings, one bishop and one pawn.
-/

open SolveChess SolveChess.WrongBishop SolveChess.Bounds SolveChess.Frozen SolveChess.Replay
open SolveChess.Square

namespace SimulationTests

def put (l : List (Square × Color × PieceKind)) (c : Color) : Position :=
  ⟨l.foldl (fun b (s, c, k) => b.set s (some ⟨c, k⟩)) .empty, c, .none, none⟩

/-! ## The mistakes of a careless model -/

/-- White to move is not in check and has only `Ka2`, after which `Qb2` mates. -/
def trap : Position := put [(a1, .white, .king), (c1, .black, .king), (a3, .white, .pawn),
  (a4, .black, .pawn), (b5, .black, .queen)] .white

theorem trap_moves : HasLegalMove trap :=
  ⟨⟨a1, a2, none⟩, (mem_fastLegalMoves_iff _ _).mp (by decide +kernel)⟩

/-- A model with no reply ready, taking the trap for stalemate, cannot call
    it safe. -/
example {A : Type} (M : Harder .white A) {a : A} (enc : M.encode trap = some a)
    (none_ : M.ready a = false) : M.safe a = false :=
  M.no_false_stalemate enc rfl trap_moves none_

/-- No model whatever can hold a position that Black wins. -/
example {A : Type} (M : Harder .white A) {s : GameState} {f : Strategy .black}
    (win : ForcesWin .black f s) : M.inside s.position = false := M.no_forced_loss win

def mated : Position := put [(a1, .white, .king), (b3, .black, .king), (b2, .black, .queen)] .white

theorem mated_mate : IsCheckmate mated := (mateB_iff (c := .black).mp (by decide +kernel)).1

example {A : Type} (M : Harder .white A) {a : A} (enc : M.encode mated = some a) :
    M.safe a = false := M.no_hidden_mate enc rfl mated_mate

/-- A capture that leads out of the model spoils the state before it. -/
example {A : Type} (M : Harder .white A) {p : Position} {a : A} {m : Move}
    (enc : M.encode p = some a) (turn : p.sideToMove ≠ .white) (leg : IsLegalMove p m)
    (out : M.encode (applyMove p m) = none) : M.safe a = false := M.no_missing_attack enc turn leg out

/-- The model has to agree about the turn. -/
example {A : Type} (M : Harder .white A) {p : Position} {a : A} (enc : M.encode p = some a) :
    M.turn a = p.sideToMove := M.turn_eq enc

/-- Its replies are legal chess moves that stay inside. -/
example {A : Type} (M : Harder .white A) {p : Position} (h : M.inside p = true)
    (turn : p.sideToMove = .white) (can : HasLegalMove p) :
    IsLegalMove p (M.play p) ∧ M.inside (applyMove p (M.play p)) = true := M.reply_inside h turn can

/-! ## The corner -/

def one := put [(a1, .white, .king), (b3, .black, .king), (f1, .black, .bishop),
  (a4, .black, .pawn)] .black
def crowd := put [(a1, .white, .king), (b3, .black, .king), (c8, .black, .bishop),
  (d7, .black, .bishop), (g8, .black, .bishop), (a4, .black, .pawn), (a5, .black, .pawn)] .black

/-- Different armies share a state. The model has forgotten the difference. -/
def seen (p : Position) := (encode false p).map fun a =>
  (a.white, a.black, decide (a.turn = .white), a.prize)
#guard seen one == seen crowd && (seen one).isSome
#guard (model false).inside one && (model false).inside crowd

/-- Black may jump in the harder game. No chess move takes the king from b3
    to h8, and the defense allows for it all the same. -/
def jump : State := ⟨a1, h8, .white, false⟩
theorem jump_allowed : attacks ⟨a1, b3, .black, false⟩ jump := ⟨rfl, rfl, by decide, by decide⟩
#guard (fastLegalMoves one).all fun m => (applyMove one m).board h8 != some ⟨.black, .king⟩

-- What the family leaves out.
def right_ := put [(a1, .white, .king), (b3, .black, .king), (g1, .black, .bishop),
  (a4, .black, .pawn)] .white
#guard !(model false).inside right_
#guard !(model false).inside (put [(d4, .white, .king), (b3, .black, .king)] .white)
#guard !(model false).inside (put [(a1, .white, .king), (b3, .black, .king),
  (h8, .black, .knight)] .white)
-- A queen on the corner is fine when White can take it, and not before.
def queened := [(b1, Color.white, PieceKind.king), (c3, .black, .king), (a1, .black, .queen)]
#guard (model false).inside (put queened .white)
#guard !(model false).inside (put queened .black)
#guard play false (put queened .white) == ⟨b1, a1, none⟩
-- The other corner needs the other bishop.
#guard (model true).inside (put [(h1, .white, .king), (f3, .black, .king),
  (c1, .black, .bishop), (h4, .black, .pawn)] .white)
#guard !(model true).inside (put [(h1, .white, .king), (f3, .black, .king),
  (f1, .black, .bishop), (h4, .black, .pawn)] .white)

/-- The game is still going at the first board. Mate follows if White helps. -/
def help : List Move := [⟨a1, b1, none⟩, ⟨b3, c3, none⟩, ⟨b1, c1, none⟩, ⟨a4, a3, none⟩,
  ⟨c1, d1, none⟩, ⟨a3, a2, none⟩, ⟨d1, c1, none⟩, ⟨a2, a1, some .queen⟩]
def line : Position → List Move → Bool
  | p, [] => mateB .black p
  | p, m :: ms => (fastLegalMoves p).contains m && line (applyMove p m) ms
#guard line { one with sideToMove := .white } help

end SimulationTests

open SimulationTests

/-- Every placement of the kings, one bishop and one pawn, for one corner. -/
def family (right : Bool) (bishop : Square) : List Position := Id.run do
  let c := corner right
  let mut out := []
  for w in Square.all do
    if w == c || near w c then
      for b in Square.all do
        for r in List.finRange 8 do
          let pawn : Square := ⟨c.file, r⟩
          let l := [w, b, bishop, pawn]
          if l.eraseDups.length == 4 then
            for t in [Color.white, .black] do
              out := put [(w, .white, .king), (b, .black, .king), (bishop, .black, .bishop),
                (pawn, .black, .pawn)] t :: out
  return out

def main : IO Unit := do
  for right in [false, true] do
    let work := Square.all.map fun s => Task.spawn fun _ =>
      let boards := (family right s).filter (model right).inside
      let hi := WrongBishop.bound right
      (boards.length, boards.all fun p => upperB .black hi p && !mateB .black p &&
        (p.sideToMove == .black || (fastLegalMoves p).isEmpty ||
          ((fastLegalMoves p).contains (play right p) &&
            (model right).inside (applyMove p (play right p)))))
    let count := (work.map (·.get.1)).sum
    unless count > 1000 do throw (IO.userError "Too few boards to test")
    unless work.all (·.get.2) do throw (IO.userError "The corner defense disagrees with the rules")
    IO.println s!"{if right then "h1" else "a1"}: {count} boards agree with the ordinary rules"
