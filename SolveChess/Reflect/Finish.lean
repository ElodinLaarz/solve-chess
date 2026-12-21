import SolveChess.Reflect.QueenSound
import SolveChess.Reflect.Develop

/-! # Closing an opening exit with a branching counterattack

A node starts on the original attacker's turn. A branch records
that attack, the defender's answer, and the rest of the proof.
Every possible attack needs an answer. A leaf must be checkmate.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Bounds Horizon Square OpeningCertificate

inductive Tree where
  | mate
  | fork (edges : List (Move × Move × Tree))

/-- The move list is for the existing bounded player. The tree supplies
    the right answer immediately, avoiding a search over all hints. -/
def accepts (hints : List Move) : Nat → Position → Tree → Bool
  | 0, p, _ => !noMate .black p
  | _+1, p, .mate => !noMate .black p
  | n+1, p, .fork edges =>
    let moves := fastLegalMoves p
    !moves.isEmpty &&
    moves.all (fun a => edges.any fun e => e.1 == a) &&
    edges.all fun (a,d,child) =>
      let q := applyMove p a
      hints.contains d && okMove q d && accepts hints n (applyMove q d) child

structure Case where
  first : Move
  tail : List Move
  depth : Nat
  hints : List Move
  tree : Tree

def Case.direct (x : Case) := directLine 4 x.first x.tail
def Case.split (x : Case) := splitLine 4 x.first x.tail
def Case.position (x : Case) := (endOf x.direct).position

def Case.paths (x : Case) : Bool :=
  let s := endOf x.direct
  let t := endOf x.split
  Queen.legalFast initialState x.direct && Queen.legalFast initialState x.split &&
  once s && once t && s.halfMoveClock == t.halfMoveClock &&
  decide (s.halfMoveClock + 2*x.depth < 100) &&
  sameKey (positionKey (pos t.position)) (positionKey s.position) &&
  s.position.sideToMove == .white

def Case.check (x : Case) := x.paths && accepts x.hints x.depth x.position x.tree

def branch (p : Position) (ms : List Move) (n : Nat) (e : Move × Move × Tree) :=
  let (a,d,t) := e
  let q := applyMove p a
  ms.contains d && okMove q d && accepts ms n (applyMove q d) t

theorem fork {p : Position} {ms : List Move} {n : Nat} {es : List (Move × Move × Tree)}
    (seen : (!(fastLegalMoves p).isEmpty &&
      (fastLegalMoves p).all fun a => es.any fun e => e.1 == a) = true)
    (arms : es.all (branch p ms n) = true) :
    accepts ms (n+1) p (.fork es) = true :=
  (Bool.and_eq_true _ _).mpr ⟨seen, arms⟩

theorem cons {p : Position} {ms : List Move} {n : Nat} {es : List (Move × Move × Tree)}
    {a d : Move} {t : Tree}
    (leg : (ms.contains d && okMove (applyMove p a) d) = true)
    (next : accepts ms n (applyMove (applyMove p a) d) t = true)
    (rest : es.all (branch p ms n) = true) :
    ((a,d,t) :: es).all (branch p ms n) = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨leg, next⟩, rest⟩

theorem one {x : Case} {xs : List Case} (hit : x.check = true)
    (rest : xs.all Case.check = true) : (x :: xs).all Case.check = true :=
  (Bool.and_eq_true _ _).mpr ⟨hit, rest⟩

end SolveChess.Reflect.Split.Develop.Finish
