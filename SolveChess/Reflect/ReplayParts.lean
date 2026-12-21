import SolveChess.ReplayParts
import SolveChess.Reflect.Paired

/-! # Apply one assembled defense at both opening histories -/

namespace SolveChess.Replay.Part

open Bounds Frozen Reflect Reflect.Split OpeningCertificate Horizon

structure Site where
  file : Fin 8
  first : Move
  tail : List Move
  clock : Nat
  witness : List Move

def Site.direct (x : Site) := directLine x.file x.first x.tail
def Site.other (x : Site) := splitLine x.file x.first x.tail

/-- A cooperative continuation to mate rules out a dead position.
    The assembled bound separately proves the guarantee for all moves. -/
def live (ms path : List Move) : Bool :=
  prefixOK initialState ms && once (endOf ms) && matePath (endOf ms).position path &&
  !(fastLegalMoves (endOf ms).position).isEmpty

def Site.check (ps : List Part) (x : Site) : Bool :=
  pairOK x.file ⟨(endOf x.direct).position, x.clock⟩ x.first x.tail &&
    live x.direct x.witness && live x.other (x.witness.map move) &&
    bound ps (endOf x.direct).position == 0 &&
    bound ps (pos (endOf x.other).position) == 0

variable {ps : List Part} {x : Site} {c : Color} {hi : Upper}

private theorem reached {ms path : List Move} (ok : live ms path = true) :
    ReachableState (endOf ms) ∧ HasLegalMove (endOf ms).position := by
  simp only [live, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at ok
  obtain ⟨⟨⟨pre, fresh⟩, finish⟩, moves⟩ := ok
  exact ⟨.replay .initial (legal_to_live pre fresh (live_of_path finish)), some_move moves⟩

/-- At a playable position, a zero threshold works with every clock and history. -/
theorem hold {p : Position} (n : Nat) (history : List PositionKey)
    (ok : ∀ p, UpperOK noKeys c hi p) (zero : hi p = 0) (alive : HasLegalMove p) :
    ForcesAtLeastDraw c.opponent (resume c hi) ⟨p,n,history⟩ := by
  have same : resume c hi = Bounds.defend noKeys c hi (claimLimit ⟨p,n,history⟩) := by
    funext t
    simp [resume, Bounds.defend, Request, noKeys]
  rw [same]
  exact defend_safe ok (fun _ h => by contradiction)
    (Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le n)) (fun h => h.1.2 alive)

def black (ps : List Part) := resume .white (bound ps)
def white (ps : List Part) := resume .black (bound ps ∘ pos)

theorem both (tested : ∀ a ∈ ps, Part.check .white a = true)
    (joined : links ps = true) (good : Site.check ps x = true) :
    pairOK x.file ⟨(endOf x.direct).position, x.clock⟩ x.first x.tail = true ∧
    ReachableState (endOf x.direct) ∧ ReachableState (endOf x.other) ∧
    ∀ n history,
      ForcesAtLeastDraw .black (black ps) ⟨(endOf x.direct).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (white ps) ⟨(endOf x.other).position,n,history⟩ := by
  simp only [Site.check, Bool.and_eq_true, beq_iff_eq] at good
  obtain ⟨⟨⟨⟨pair, a⟩, b⟩, za⟩, zb⟩ := good
  obtain ⟨ra, ma⟩ := reached a
  obtain ⟨rb, mb⟩ := reached b
  have valid := closed tested joined
  exact ⟨pair, ra, rb, fun n h =>
    ⟨hold n h valid za ma, hold n h (Reflect.upper valid) zb mb⟩⟩

theorem opening (tested : ∀ a ∈ ps, Part.check .white a = true)
    (joined : links ps = true) (good : Site.check ps x = true) :
    ForcesAtLeastDraw .black (black ps) (endOf x.direct) ∧
    ForcesAtLeastDraw .white (white ps) (endOf x.other) := by
  have wins := (both tested joined good).2.2.2
  exact ⟨(wins (endOf x.direct).halfMoveClock (endOf x.direct).history).1,
    (wins (endOf x.other).halfMoveClock (endOf x.other).history).2⟩

end SolveChess.Replay.Part
