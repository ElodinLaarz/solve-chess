import SolveChess.CagePlan
import SolveChess.Reflect.Bounds
import SolveChess.Horizon.Join

/-! # Turn a family of checking moves into two playable defenses -/

namespace SolveChess.Cage

open Bounds Frozen Horizon

variable {g : Plan} {p : Position}

def Plan.cover (g : Plan) (p : Position) : Bool :=
  if p.sideToMove = .white then
    (fastLegalMoves p).all (fun a => g.inside (applyMove p a).board)
  else g.inside p.board

def Plan.bound (g : Plan) (p : Position) : Nat := if g.cover p then 0 else 150

theorem Plan.respects (g : Plan) : Respects g.bound := by
  intro p q eq
  have turn : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  have h : g.cover p = true ↔ g.cover q = true := by
    simp only [cover, turn, board]
    split
    · simp only [List.all_eq_true, mem_fastLegalMoves_iff,
        isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]
    rfl
  simp only [bound, h]

theorem safe (ok : g.check = true) (side : p.sideToMove = .black)
    (inside : g.inside p.board = true) : ¬Mate .white p := by
  obtain ⟨m, legal, _⟩ := step ok side inside
  exact fun mat => mat.1.2 ⟨m, legal⟩

theorem valid (ok : g.check = true) (p : Position) : UpperOK noKeys .white g.bound p := by
  by_cases covered : g.cover p = true
  case neg => exact .inl (by simp [Plan.bound, covered])
  have stop (m : Move) (h : g.cover (applyMove p m) = true) :
      Stops noKeys .white g.bound p m := by
    refine ⟨.inr ?_, ?_⟩
    · simp [Plan.bound, h]
    cases turn : (applyMove p m).sideToMove with
    | white => exact fun mat => by simpa [turn, Color.opponent] using mat.2
    | black => exact safe ok turn (by simpa [Plan.cover, turn] using h)
  refine .inr (.inr (.inr (.inr ?_)))
  unfold Plan.cover at covered
  split at covered <;> rename_i turn
  · rw [if_pos turn]
    intro m leg
    apply stop
    have reply := List.all_eq_true.mp covered m ((mem_fastLegalMoves_iff _ _).mpr leg)
    simpa [Plan.cover, applyMove, turn, Color.opponent] using reply
  rw [if_neg turn]
  have side : p.sideToMove = .black := by cases h : p.sideToMove <;> simp_all
  obtain ⟨m, leg, back⟩ := step ok side covered
  refine ⟨m, leg, stop m ?_⟩
  rw [Plan.cover, if_pos (by simp [applyMove, side, Color.opponent])]
  exact List.all_eq_true.mpr fun a mem => back _ ((mem_fastLegalMoves_iff _ _).mp mem)

def black (g : Plan) := resume .white g.bound
def white (g : Plan) := resume .black (g.bound ∘ Reflect.pos)

theorem both (ok : g.check = true) {s t : GameState}
    (direct : s.position.sideToMove = .black) (cover : g.inside s.position.board = true)
    (other : (Reflect.pos t.position).sideToMove = .black)
    (paired : g.inside (Reflect.pos t.position).board = true) :
    ForcesAtLeastDraw .black (black g) s ∧ ForcesAtLeastDraw .white (white g) t := by
  have base (p : Position) (turn : p.sideToMove = .black) (hit : g.inside p.board = true) :
      g.bound p = 0 := by simp [Plan.bound, Plan.cover, turn, hit]
  constructor
  · have same : black g = Bounds.defend noKeys .white g.bound (claimLimit s) := by
      funext u
      simp [black, resume, Bounds.defend, Request, noKeys]
    rw [same]
    exact defend_safe (valid ok) (by simp [noKeys]) (by simp [base _ direct cover])
      (safe ok direct cover)
  have same : white g =
      Bounds.defend noKeys .black (g.bound ∘ Reflect.pos) (claimLimit t) := by
    funext u
    simp [white, resume, Bounds.defend, Request, noKeys]
  rw [same]
  exact defend_safe (Reflect.upper (valid ok)) (by simp [noKeys])
    (by simp [base _ other paired]) (fun mat => safe ok other paired
      ((Reflect.mated (c := .black)).mpr mat))

end SolveChess.Cage
