import SolveChess.QueenCage
import SolveChess.Replay
import SolveChess.Reflect.QueenSound

/-! # Applying a checked plan at two actual opening histories -/

namespace SolveChess.Cage

open Bounds Frozen Horizon OpeningCertificate Reflect.Split

/-- Tabulate the square constraints once when building the plan.
    Constructing this array in the lookup function repeats the work. -/
def Plan.cached (g : Plan) : Plan :=
  let a := Array.ofFn (fun i : Fin 8 => Array.ofFn (fun j : Fin 8 => g.base ⟨i,j⟩))
  {g with base := fun s => a[s.file.val]![s.rank.val]!}

theorem Plan.cached_eq (g : Plan) : g.cached = g := by
  cases g
  simp [cached]

def route : Position → List Move → Bool
  | p, [] => Replay.mateB p.sideToMove.opponent p
  | p, m :: ms => okMove p m && route (applyMove p m) ms

private theorem witness {p : Position} {ms : List Move} (ok : route p ms = true) :
    matePath p ms = true := by
  induction ms generalizing p with
  | nil => exact decide_eq_true (Replay.mateB_iff.mp ok).1
  | cons m ms ih =>
    obtain ⟨legal, rest⟩ := (Bool.and_eq_true _ _).mp ok
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Contact.legal_ok legal), ih rest⟩

/-- Only a necessary condition for repetition. The count of an exact
    key is bounded by the count of its projection. -/
def project (k : PositionKey) :=
  (k.sideToMove, k.board Square.e2, k.board Square.e7, k.board Square.h4, k.board Square.h5)

def early (s : GameState) : Bool :=
  let tags := s.history.map project
  tags.all (fun x => decide (tags.count x < 5))

theorem few {s : GameState} (ok : early s = true) (x : PositionKey) : s.history.count x < 5 := by
  have le (xs : List PositionKey) : xs.count x ≤ (xs.map project).count (project x) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases same : a = x
      · simp [same, ih]
      simp only [List.count_cons, List.map_cons, beq_iff_eq, same, if_false]
      omega
  refine Nat.lt_of_le_of_lt (le _) ?_
  by_cases mem : project x ∈ s.history.map project
  · exact of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  simp [List.count_eq_zero_of_not_mem mem]

def live (ms path : List Move) : Bool :=
  let s := endOf ms
  Reflect.Split.Queen.legalFast initialState ms && early s && route s.position path

theorem reached {ms path : List Move} (ok : live ms path = true) :
    ReachableState (endOf ms) := by
  simp only [live, Bool.and_eq_true] at ok
  exact .replay .initial (legal_before_five (Reflect.Split.Queen.fast_prefix ok.1.1) (few ok.1.2)
    (live_of_path (witness ok.2)))

def paired (g : Plan) (xs ys path : List Move) : Bool :=
  let s := endOf xs
  let t := endOf ys
  s.position.sideToMove == .black && g.inside s.position.board &&
  s.halfMoveClock == t.halfMoveClock &&
  sameKey (positionKey (Reflect.pos t.position)) (positionKey s.position) &&
  live xs path && live ys (path.map Reflect.move)

theorem defended {g : Plan} {xs ys path : List Move} (ok : g.check = true)
    (matchup : paired g xs ys path = true) :
    ReachableState (endOf xs) ∧ ReachableState (endOf ys) ∧
    ForcesAtLeastDraw .black (black g) (endOf xs) ∧
    ForcesAtLeastDraw .white (white g) (endOf ys) := by
  simp only [paired, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at matchup
  obtain ⟨⟨⟨⟨⟨side, cover⟩, _⟩, same⟩, left⟩, right⟩ := matchup
  exact ⟨reached left, reached right, both ok side cover
    ((congrArg PositionKey.sideToMove same).trans side)
    (by rw [show (Reflect.pos (endOf ys).position).board = (endOf xs).position.board from
      congrArg PositionKey.board same]; exact cover)⟩

end SolveChess.Cage
