import SolveChess.Reflect.Threats
import SolveChess.Reflect.Sixth

/-! # Use the mating scores themselves as a full-game defense

The first move may reset the clock. Check that move at the real histories
for the win. For a non-loss it suffices to keep the score positive.
This reuses the same certified branches under any clock and history.
-/

namespace SolveChess.Reflect.Split.Develop.Threats

open Bounds Frozen Horizon Finish

theorem valid (xs : List Attack) : Ranked.Valid .black (scores xs) := by
  rw [scores_eq]
  apply Ranked.valid
  exact List.all_eq_true.mpr fun _ h => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    exact y.checked

/-- Include the positions before the first checked moves. This bound
    can be combined with defenses that have no mating deadline. -/
def fromAttacks (xs : List Attack) : OpeningReplay.Defense where
  bound := Sixth.hold (Ranked.advance .black (scores xs))
  respects := by
    have h : Respects (scores xs) := by rw [scores_eq]; exact Ranked.same _
    intro p q eq
    simp only [Sixth.hold, Ranked.advance_respects (c := .black) h p q eq]
  valid := Sixth.safe (Ranked.advance_valid (valid xs))

/-- These roots need no clock credit, even if the selected first move
    is a capture or pawn move. -/
theorem freeRoot {xs : List Attack} (x : Attack) (mem : x ∈ xs) :
    (fromAttacks xs).bound (endOf x.plan.direct.dropLast).position = 0 := by
  simp only [fromAttacks, Sixth.hold, if_pos (scored x mem).1.2.1]

/-- Remove exactly the requests justified by a matched position key.
    The caller must account for each original request. Any unmatched
    entry keeps its full clock requirement in the remaining table. -/
def reduce (xs : List Attack) {before after : Table}
    (cover : ∀ e ∈ before.entries, e ∈ after.entries ∨
      ∃ x ∈ xs, positionKey e.position = positionKey (endOf x.plan.direct.dropLast).position) :
    Responses.Reduction before after := by
  intro d done
  refine ⟨OpeningReplay.merge d (fromAttacks xs), List.all_eq_true.mpr ?_⟩
  intro e mem
  apply decide_eq_true
  rcases cover e (Array.mem_toList_iff.mp mem) with kept | ⟨x, member, key⟩
  · exact Nat.le_trans (Nat.min_le_left _ _)
      (of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr kept)))
  apply Nat.le_trans (Nat.min_le_right _ _)
  rw [(fromAttacks xs).respects _ _ key, freeRoot x member]
  exact Nat.zero_le _

def blackPlayer (xs : List Attack) :=
  resume .white (fromAttacks xs).bound

def whitePlayer (xs : List Attack) :=
  resume .black (Sixth.hold (Ranked.advance .white (scores xs ∘ pos)))

/-- One pair of strategies handles all members of the collection.
    At arbitrary histories a claim may prevent mate, but it also
    prevents defeat. Neither strategy needs the original opening line. -/
theorem defendAttacks {xs : List Attack} (x : Attack) (mem : x ∈ xs) :
    ReachableState (endOf x.plan.direct.dropLast) ∧
    ReachableState (endOf x.plan.split.dropLast) ∧
    ∀ n history,
      ForcesAtLeastDraw .black (blackPlayer xs)
        ⟨(endOf x.plan.direct.dropLast).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (whitePlayer xs)
        ⟨(endOf x.plan.split.dropLast).position,n,history⟩ := by
  obtain ⟨⟨da, ka, ma⟩, ⟨db, kb, mb⟩⟩ := scored x mem
  refine ⟨da.1, db.1, fun n h => ⟨?_, ?_⟩⟩
  · exact Replay.Part.hold n h (fromAttacks xs).valid
      (by simp [fromAttacks, Sixth.hold, ka]) ma
  · exact Replay.Part.hold n h
      (Sixth.safe (Ranked.advance_valid (Ranked.reflect (valid xs))))
      (by simp [Sixth.hold, kb]) mb

end SolveChess.Reflect.Split.Develop.Threats
