import SolveChess.Contact.Window
import SolveChess.Reflect.Guided

/-! # Which mating plans work from a different arrival?

A first move that resets the clock also cuts off the old history.
For a non-resetting first move, test whether the opponent can declare
a non-resetting reply and claim a draw from clock 98 onward.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon OpeningCertificate Contact

namespace EntryClock

variable {s t : GameState} {m : Move} {c : Color} {f : Strategy c} {n : Nat}
    {ms : List Move}

def resets (ms : List Move) : Bool :=
  match ms.getLast? with
  | none => false
  | some m => resetsHalfMoveClock (endOf ms.dropLast).position m

def claimable (ms : List Move) : Bool :=
  let p := (endOf ms).position
  !ms.isEmpty && !resets ms && (fastLegalMoves p).any fun a => !resetsHalfMoveClock p a

/-- Play the certified first move. After it, the same positional
    strategy meets its original deadline on any reachable arrival. -/
def Transfers (c : Color) (ms : List Move) (f : Strategy c) (n : Nat) : Prop :=
  ∀ s, ReachableState s → Ongoing s →
    positionKey s.position = positionKey (endOf ms.dropLast).position →
    ∃ m, ms.getLast? = some m ∧ ForcesBy c (Guard.lead s m f) s (n+1)

def NeedsEarlierClock (c : Color) (ms : List Move) : Prop :=
  ∀ s : GameState, Ongoing s →
    positionKey s.position = positionKey (endOf ms.dropLast).position →
    98 ≤ s.halfMoveClock → ∀ (m : Move), ms.getLast? = some m →
    ∀ g : Strategy c, g s = .move m → ¬ ForcesWin c g s

private theorem sameClock {p q : Position} (eq : positionKey p = positionKey q) (d : Move) :
    resetsHalfMoveClock p d = resetsHalfMoveClock q d := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  simp only [Frozen.reset_eq, isPawnMove, board]

private theorem transfer (legal : LegalLine initialState ms)
    (side : (endOf ms).position.sideToMove = c.opponent)
    (play : ∀ u v, u.position = v.position → f u = f v)
    (win : ForcesBy c f (endOf ms) n) (zero : resets ms = true) :
    Transfers c ms f n := by
  have ne : ms ≠ [] := by rintro rfl; contradiction
  suffices ∀ (ds : List Move) (d : Move), ms = ds ++ [d] → Transfers c ms f n from
    this ms.dropLast (ms.getLast ne) (List.dropLast_concat_getLast ne).symm
  rintro ds d rfl s reach live eq
  obtain ⟨prior, last⟩ := Guard.lastLegal legal
  have after : endOf (ds ++ [d]) = stepState (endOf ds) d := by simp [endOf]
  rw [after] at side win
  simp only [resets, List.getLast?_concat, List.dropLast_concat] at zero
  rw [List.dropLast_concat] at eq
  have turn : (endOf ds).position.sideToMove = c := by
    simpa [stepState, applyMove] using congrArg Color.opponent side
  have on : s.position.sideToMove = c := (congrArg PositionKey.sideToMove eq).trans turn
  have leg := (isLegalMove_iff_of_positionKey_eq eq d).mpr last.2
  have pre : ReachableState (endOf ds) := .replay .initial prior
  have old := reset_same pre last.2 zero
  have new := reset_same reach leg ((sameClock eq d).trans zero)
  rw [applyMove_eq_of_positionKey_eq eq] at new
  exact ⟨d, by simp, Guard.first on ⟨live,leg⟩ ((old.trans new.symm).deadline play win)⟩

private theorem tooLate (turn : s.position.sideToMove = c.opponent)
    (a : Move) (leg : IsLegalMove s.position a) (claim : CanClaimDrawAfter s a) :
    ¬ ForcesWin c f s := by
  intro won
  have different := winnerOf_ne_draw c
  cases won with
  | terminal done result =>
    cases done with
    | checkmate mate => exact mate.2 ⟨a,leg⟩
    | _ => exact different (Eq.symm result)
  | oppTurn _ _ _ after _ => exact different (Eq.symm (after a leg claim))
  | ownMove _ own | ownDrawWithMove _ own | ownDrawNow _ own =>
    exact Color.self_ne_opponent c (own.symm.trans turn)

theorem earlier (side : (endOf ms).position.sideToMove = c.opponent)
    (test : claimable ms = true) : NeedsEarlierClock c ms := by
  intro s live eq late m last g pick won
  have parts := List.getLast?_eq_some_iff.mp last
  obtain ⟨ds,rfl⟩ := parts
  have after : endOf (ds ++ [m]) = stepState (endOf ds) m := by simp [endOf]
  rw [after] at side
  rw [List.dropLast_concat] at eq
  have turn : (endOf ds).position.sideToMove = c := by
    simpa [stepState, applyMove] using congrArg Color.opponent side
  have on : s.position.sideToMove = c := (congrArg PositionKey.sideToMove eq).trans turn
  simp only [claimable, resets, last, List.dropLast_concat, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_true, mem_fastLegalMoves_iff, after] at test
  obtain ⟨⟨_,quiet⟩,a,leg,reply⟩ := test
  have next : (stepState s m).position = (stepState (endOf ds) m).position :=
    applyMove_eq_of_positionKey_eq eq m
  rw [← next] at side leg reply
  have claim : CanClaimDrawAfter (stepState s m) a := by
    right
    rw [← sameClock eq] at quiet
    change resetsHalfMoveClock (applyMove s.position m) a = false at reply
    simp only [stepState, reply, quiet, Bool.false_eq_true, ↓reduceIte]
    omega
  cases won with
  | terminal done => exact live ⟨_,done⟩
  | ownMove _ _ choice _ nextWin =>
    cases Action.move.inj (pick.symm.trans choice)
    exact tooLate side a leg claim nextWin
  | oppTurn _ opp => exact Color.self_ne_opponent c (on.symm.trans opp)
  | ownDrawNow _ _ choice | ownDrawWithMove _ _ choice => rw [pick] at choice; contradiction

def Result (c : Color) (ms : List Move) (f : Strategy c) (n : Nat) : Prop :=
  (resets ms = true → Transfers c ms f n) ∧
  (claimable ms = true → NeedsEarlierClock c ms)

/-- The deadline includes the proposed first move. The entry move is
    fixed, then the two players use the same merged score table. -/
theorem both {xs : List Threats.Attack} {x : Threats.Attack} (mem : x ∈ xs) :
    Result .black x.plan.direct (Ranked.play .black (Threats.scores xs)) (2*x.plan.depth) ∧
    Result .white x.plan.split (Ranked.play .white (Threats.scores xs ∘ pos)) (2*x.plan.depth) := by
  rw [Threats.scores_eq]
  have ok : (xs.map Threats.Attack.plan).all Case.check = true := by
    apply List.all_eq_true.mpr
    intro y h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact a.checked
  have wins := Ranked.both ok (List.mem_map.mpr ⟨x, mem, rfl⟩)
  obtain ⟨direct, white, other, black⟩ := Guard.entryFacts x.checked wins.1.2 wins.2.2
  have acts (color : Color) (r : Bounds.Lower) (u v : GameState) (eq : u.position = v.position) :
      Ranked.play color r u = Ranked.play color r v := by simp [Ranked.play, eq]
  exact ⟨⟨transfer direct white (acts .black _) wins.1.2, earlier white⟩,
    ⟨transfer other black (acts .white _) wins.2.2, earlier black⟩⟩

end EntryClock
end SolveChess.Reflect.Split.Develop.Finish
