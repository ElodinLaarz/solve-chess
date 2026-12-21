import SolveChess.Reflect.Responses

/-! # One ranked counterattack table for a mixed opening frontier

A positive rank gives a mating deadline for fresh histories. Forgetting
the deadline gives an unconditional defense at any clock and history.
Other rows can return to the opening frontier, provided a simultaneous
move check covers every attack. All remaining requests keep their clocks.
-/

namespace SolveChess.Reflect.Split.Develop.Sixth

open Bounds Frozen Horizon OpeningCertificate OpeningReplay Finish.Ranked

variable {t src dst rows : Table} {p : Position} {c : Color} {r : Lower}

def step (r : Lower) (p : Position) (v : Nat) : Bool :=
  let ms := fastLegalMoves p
  let up := fun m => decide (v < r (applyMove p m))
  Replay.mateB .black p ||
    (decide (v < 100) && !ms.isEmpty &&
      if p.sideToMove == .black then ms.any up else ms.all up)

def check (t : Table) : Bool :=
  t.entries.toList.all fun e => t.shows e && step t.lower e.position e.bound

private theorem progress {v : Nat} (h : step r p v = true) : Progress .black r p v := by
  simp only [step, Bool.or_eq_true, Replay.mateB_iff, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq] at h
  rcases h with done | ⟨⟨small, has⟩, moves⟩
  · exact .inl done
  refine .inr ⟨small, Replay.some_move has, ?_⟩
  split at moves <;> rename_i side
  · rw [if_pos side]
    simpa only [List.any_eq_true, decide_eq_true_eq, mem_fastLegalMoves_iff] using moves
  rw [if_neg side]
  simpa only [List.all_eq_true, decide_eq_true_eq, mem_fastLegalMoves_iff] using moves

theorem sound (ok : check t = true) : Valid .black t.lower := by
  intro q yes
  unfold Table.lower at yes
  cases h : t.find? q with
  | none => simp [h] at yes
  | some v =>
    obtain ⟨e, mem, eq, same⟩ := Table.find?_mem h
    have pass := List.all_eq_true.mp ok e (Array.mem_toList_iff.mpr mem)
    have good := progress ((Bool.and_eq_true _ _).mp pass).2
    have b : e.position.board = q.board := congrArg PositionKey.board eq
    have turn : e.position.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
    have score : t.lower q = e.bound := by simp [Table.lower, h, same]
    rw [score]
    simp only [Progress, Mate, IsCheckmate, HasLegalMove, b, turn,
      isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq] at good ⊢
    exact good

/-- Ranks are only used to prove progress. Repetition and clock claims
    may spoil a win, but cannot spoil this guarantee. -/
def hold (r : Lower) : Upper := fun p => if 0 < r p then 0 else 150

theorem safe (ok : Valid c r) (p : Position) : UpperOK noKeys c.opponent (hold r) p := by
  by_cases yes : 0 < r p
  case neg => exact .inl (by simp [hold, yes])
  rcases ok _ yes with mat | ⟨_, _, path⟩
  · exact .inr (.inr (.inl mat.1.2))
  have stop (m : Move) (up : r p < r (applyMove p m)) :
      Stops noKeys c.opponent (hold r) p m := by
    have positive := Nat.lt_trans yes up
    refine ⟨.inr ?_, ?_⟩
    · simp [hold, positive]
    intro lost
    have won := (ok _ positive).resolve_right (fun h => lost.1.2 h.2.1)
    exact Color.self_ne_opponent c (won.2.symm.trans lost.2)
  refine .inr (.inr (.inr (.inr ?_)))
  split at path <;> rename_i turn
  · rw [if_neg (by simp [turn])]
    obtain ⟨m, leg, up⟩ := path
    exact ⟨m, leg, stop m up⟩
  rw [if_pos (opponent turn)]
  exact fun a leg => stop a (path a leg)

def defense (t : Table) (ok : check t = true) : Defense where
  bound := hold t.lower
  respects p q eq := by simp only [hold, t.lower_respects p q eq]
  valid := safe (sound ok)

/-- One pair of executable players handles all rows with a sufficient
    rank. Both actual histories have to pass the opening check. -/
theorem winPair {f : Fin 8} {e : Entry} {m : Move} {tail : List Move} {n : Nat}
    (ok : check t = true) (paths : pairOK f e m tail = true)
    (rank : 100 - n ≤ t.lower e.position) (early : e.bound + n < 100) :
    (ReachableState (endOf (directLine f m tail)) ∧
      ForcesBy .black (play .black t.lower) (endOf (directLine f m tail)) n) ∧
    (ReachableState (endOf (splitLine f m tail)) ∧
      ForcesBy .white (play .white (t.lower ∘ pos)) (endOf (splitLine f m tail)) n) := by
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at paths
  obtain ⟨⟨⟨⟨⟨⟨⟨pa, sa⟩, ca⟩, ka⟩, pb⟩, sb⟩, cb⟩, kb⟩ := paths
  have a := forces t.lower_respects (sound ok)
    (Nat.le_trans rank (Nat.le_of_eq (t.lower_respects _ _ ka).symm)) (ca ▸ early) sa
  have b := forces (Reflect.respects t.lower_respects) (Finish.Ranked.reflect (sound ok))
    (Nat.le_trans rank (Nat.le_of_eq (t.lower_respects _ _ kb).symm)) (cb ▸ early) sb
  have reach {ms : List Move} {z : Color} {g : Strategy z}
      (pre : prefixOK initialState ms = true) (fresh : once (endOf ms) = true)
      (win : ForcesBy z g (endOf ms) n) : ReachableState (endOf ms) := by
    have h := Frozen.test_iff.mpr (show ∃ g, ForcesWin z g (endOf ms) from ⟨_, win.1⟩)
    exact .replay .initial (legal_to_live pre fresh (not_dead ((once_test fresh z).symm.trans h)))
  exact ⟨⟨reach pa sa a, a⟩, reach pb sb b, b⟩

/-- Every old request is either part of the locally checked region
    or independently retained, possibly at an earlier clock. -/
def covers (src rows dst : Table) : Bool :=
  src.entries.toList.all fun e =>
    Replies.listed rows e.position e.bound || Replies.listed dst e.position e.bound

private theorem covered {d : Defense} {e : Entry} (done : answers d.bound t = true)
    (hit : Replies.listed t e.position e.bound = true) : d.bound e.position ≤ e.bound := by
  obtain ⟨n, found, le⟩ := Replies.listed_iff.mp hit
  obtain ⟨a, mem, eq, same⟩ := Table.find?_mem found
  rw [← d.respects _ _ eq]
  exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp done a
    (Array.mem_toList_iff.mpr mem))) (same ▸ le)

def reduce {prior : Defense} (moves : Responses.check prior rows dst = true)
    (all : covers src rows dst = true) : Responses.Reduction src dst := by
  intro d done
  refine ⟨Responses.extend prior d moves done, List.all_eq_true.mpr ?_⟩
  intro e mem
  apply decide_eq_true
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp all e mem) with back | keep
  · exact covered (d := Responses.extend prior d moves done) (e := e)
      (Responses.restores moves done) back
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _)
    (covered (d := d) (e := e) done keep))

end SolveChess.Reflect.Split.Develop.Sixth
