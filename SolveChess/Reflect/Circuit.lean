import SolveChess.Reflect.OpeningReplay
import SolveChess.Reflect.Play

/-! # Certify a checking defense with returns

A fork answers every legal escape with a check. A branch may finish
in mate or rejoin a strict ancestor on the same path. The depth only
bounds the certificate. The resulting defense has no deadline.
-/

namespace SolveChess.Reflect.Split.Develop.Circuit

open Bounds Frozen Horizon OpeningCertificate

inductive Tree where
  | mate
  | back
  | fork (edges : List (Move × Move × Tree))

def test : Nat → List Position → Position → Tree → Bool
  | _, _, p, .mate => !noMate .black p
  | _, past, p, .back => Finish.known past p
  | 0, _, _, .fork _ => false
  | n+1, past, p, .fork es =>
    let moves := fastLegalMoves p
    !moves.isEmpty &&
    moves.all (fun a => es.any fun e => e.1 == a) &&
    es.all fun (a,d,t) =>
      let q := applyMove p a
      let r := applyMove q d
      moves.contains a && okMove q d && Fast.fastInCheck r.board r.sideToMove &&
        test n (p :: past) r t

def nodes : Nat → Position → Tree → List Position
  | n+1, p, .fork es =>
    p :: es.flatMap fun (a,d,t) => nodes n (applyMove (applyMove p a) d) t
  | _, p, _ => [p]

structure Plan where
  first : Move
  tail : List Move
  witness : List Move
  depth : Nat
  tree : Tree

def Plan.direct (x : Plan) := directLine 4 x.first x.tail
def Plan.split (x : Plan) := splitLine 4 x.first x.tail
def Plan.position (x : Plan) := (endOf x.direct).position

def route : Position → List Move → Bool
  | p, [] => Replay.mateB p.sideToMove.opponent p
  | p, m :: ms => okMove p m && route (applyMove p m) ms

theorem route_iff {p : Position} {ms : List Move} :
    route p ms = true ↔ matePath p ms = true := by
  induction ms generalizing p with
  | nil => simp only [route, matePath, Replay.mateB_iff, Mate, decide_eq_true_eq, and_true]
  | cons m ms ih =>
    simp only [route, matePath, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact and_congr ⟨Contact.legal_ok, fun leg => by
      simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Fast.fastInCheck_iff,
        Bool.not_eq_true', ← Bool.not_eq_true]
      exact leg⟩ Iff.rfl

/-- A cooperative continuation to mate establishes liveness only.
    The two histories and the defense are checked separately. -/
def Plan.paths (x : Plan) : Bool :=
  let s := endOf x.direct
  let t := endOf x.split
  Queen.legalFast initialState x.direct && Queen.legalFast initialState x.split &&
  once s && once t && s.halfMoveClock == t.halfMoveClock &&
  sameKey (positionKey (pos t.position)) (positionKey s.position) &&
  s.position.sideToMove == .white && Fast.fastInCheck s.position.board .white &&
  route s.position x.witness && route t.position (x.witness.map move)

def Plan.check (x : Plan) := x.paths && test x.depth [] x.position x.tree

def collect (plans : List Plan) := plans.flatMap fun x => nodes x.depth x.position x.tree

end SolveChess.Reflect.Split.Develop.Circuit
