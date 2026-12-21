import SolveChess.Reflect.Match
import SolveChess.Reflect.Table

/-! # Interpret an exit at its actual history in both move orders -/

namespace SolveChess.Reflect.Split

open Bounds Horizon Frozen OpeningCertificate

def directLine (f : Fin 8) (m : Move) (tail : List Move) := before f m ++ tail
def splitLine (f : Fin 8) (m : Move) (tail : List Move) := after f m ++ tail.map move

/-- Independent of the coverage test. In particular we must check both
    histories, since move generation alone says nothing about repetition. -/
def pairOK (f : Fin 8) (e : Entry) (m : Move) (tail : List Move) : Bool :=
  let a := directLine f m tail
  let b := splitLine f m tail
  let s := endOf a
  let t := endOf b
  prefixOK initialState a && once s && s.halfMoveClock == e.bound &&
    sameKey (positionKey s.position) (positionKey e.position) &&
    prefixOK initialState b && once t && t.halfMoveClock == e.bound &&
    sameKey (positionKey (pos t.position)) (positionKey e.position)

variable {f : Fin 8} {e : Entry} {m : Move} {tail : List Move}

private theorem reached {ms : List Move} {c : Color} (prefixCheck : prefixOK initialState ms = true)
    (fresh : once (endOf ms) = true)
    (win : wins noKeys c (endOf ms).position (endOf ms).halfMoveClock = true) :
    ReachableState (endOf ms) ∧ ∃ g, ForcesWin c g (endOf ms) :=
  ⟨.replay .initial (legal_to_live prefixCheck fresh (not_dead win)),
    Frozen.test_iff.mp ((once_test fresh _).trans win)⟩

/-- A winning exit supplies the witness of life needed to rule out a
    premature automatic ending along either prefix. -/
theorem pair_wins (paths : pairOK f e m tail = true)
    (win : wins noKeys .white e.position e.bound = true) :
    ReachableState (endOf (directLine f m tail)) ∧
    HasValue (endOf (directLine f m tail)) .whiteWins ∧
    ReachableState (endOf (splitLine f m tail)) ∧
    HasValue (endOf (splitLine f m tail)) .blackWins := by
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at paths
  obtain ⟨⟨⟨⟨⟨⟨⟨pa, sa⟩, ca⟩, ka⟩, pb⟩, sb⟩, cb⟩, kb⟩ := paths
  have a := reached (c := .white) pa sa (by rw [ca, wins_congr ka]; exact win)
  have b := reached (c := .black) pb sb (by
    rw [cb, ← wins_iff, wins_congr kb]
    exact win)
  exact ⟨a.1, a.2, b⟩

/-- A different side of the pair may be easier to defend at each exit.
    This uses the exact reference cutoff. Use finish_table with local
    bounds for an efficient player. -/
theorem solve_pairs {home exits : Table}
    (start : roots f home = true) (checked : Replies.check .white home exits = true)
    (safe : ∀ x ∈ exits.entries, ∃ a ms, pairOK f x a ms = true ∧
      ((∃ g, ForcesAtLeastDraw .black g (endOf (directLine f a ms))) ∨
       (∃ g, ForcesAtLeastDraw .white g (endOf (splitLine f a ms))))) : HasValue initialState .draw := by
  refine (finish_table start checked (cutoff_congr .white) (valid_cutoff .white) ?_).hasValue
  apply List.all_eq_true.mpr
  intro x mem
  apply decide_eq_true
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨a, ms, ok, either⟩ := safe x (Array.mem_toList_iff.mp mem)
  have small := Nat.lt_of_lt_of_le lt (cutoff_le _ _)
  obtain ⟨_, directWin, _, splitWin⟩ := pair_wins ok ((cutoff_iff small).mpr lt)
  rcases either with ⟨_, hold⟩ | ⟨_, hold⟩
  · exact cannot_win (c := .white) hold (Frozen.test_iff.mpr directWin)
  · exact cannot_win (c := .black) hold (Frozen.test_iff.mpr splitWin)

theorem decisive_pair {home exits : Table}
    (start : roots f home = true) (checked : Replies.check .white home exits = true)
    (paired : ∀ x ∈ exits.entries, ∃ a ms, pairOK f x a ms = true)
    (out : ¬ HasValue initialState .draw) :
    ∃ x ∈ exits.entries, ∃ a ms, pairOK f x a ms = true ∧
      ReachableState (endOf (directLine f a ms)) ∧
      HasValue (endOf (directLine f a ms)) .whiteWins ∧
      ReachableState (endOf (splitLine f a ms)) ∧
      HasValue (endOf (splitLine f a ms)) .blackWins := by
  obtain ⟨x, mem, _, win⟩ := decisive_exit start checked out
  obtain ⟨a, ms, ok⟩ := paired x mem
  exact ⟨x, mem, a, ms, ok, pair_wins ok win⟩

end SolveChess.Reflect.Split
