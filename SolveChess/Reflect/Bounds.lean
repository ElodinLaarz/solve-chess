import SolveChess.Reflect.Rules
import SolveChess.ExactComplete

/-! # One set of clock bounds can serve both colors -/

namespace SolveChess.Reflect

open Bounds Frozen

variable {p q : Position} {m : Move} {b : Board} {c : Color}

theorem has_ep : HasLegalEnPassant (pos p) ↔ HasLegalEnPassant p := by
  rw [HasLegalEnPassant, exists_move, HasLegalEnPassant]
  simp only [legal, ep]

theorem target (a : Position) :
    effectiveEnPassant (pos a) = (effectiveEnPassant a).map sq := by
  unfold effectiveEnPassant
  by_cases h : HasLegalEnPassant a
  · rw [if_pos (has_ep.mpr h), if_pos h]; rfl
  rw [if_neg (mt has_ep.mp h), if_neg h]; rfl

def key (x : PositionKey) : PositionKey :=
  ⟨board x.board, x.sideToMove.opponent, rights x.castling, x.effectiveEnPassant.map sq⟩

theorem position_key (a : Position) : positionKey (pos a) = key (positionKey a) := by
  rw [positionKey, castle_rights, target]
  rfl

theorem respects {hi : Upper} (h : Respects hi) : Respects (hi ∘ pos) := by
  intro p q eq
  exact h _ _ (by rw [position_key, position_key, eq])

theorem resets (a : Position) (d : Move) :
    resetsHalfMoveClock (pos a) (move d) = resetsHalfMoveClock a d := by
  simp only [reset_eq, isPawnMove, pos, move, get, Option.isSome_map]
  cases a.board d.fromSq <;> rfl

private theorem allKings
    (h : ∀ s x, b s = some x → x.kind = .king) :
    ∀ s x, board b s = some x → x.kind = .king := by
  intro s x eq
  obtain ⟨y, orig, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact h (sq s) y orig

theorem bare : OnlyNonAdjacentKings (board b) ↔ OnlyNonAdjacentKings b := by
  have one {a : Board} (h : OnlyNonAdjacentKings a) : OnlyNonAdjacentKings (board a) :=
    ⟨allKings h.1, mt (check (c := .black)).mp h.2.2, mt (check (c := .white)).mp h.2.1⟩
  exact ⟨fun h => by simpa using one h, one⟩

theorem mated : Mate c.opponent (pos p) ↔ Mate c p := by
  rw [Mate, mate, Mate]
  exact and_congr_right fun _ => color_inj

theorem stops {hi : Upper} :
    Stops noKeys c.opponent hi (pos p) (move m) ↔ Stops noKeys c (hi ∘ pos) p m := by
  simp only [Stops, noKeys, apply_move, resets, mated, Function.comp_apply]

theorem upper {hi : Upper} (ok : ∀ a, UpperOK noKeys c hi a) (a : Position) :
    UpperOK noKeys c.opponent (hi ∘ pos) a := by
  have opposite : ∀ t, UpperOK noKeys c.opponent.opponent hi t := by simpa
  have old := opposite (pos a)
  rcases old with big | ⟨side, late⟩ | stuck | kings | branches
  · exact .inl big
  · exact .inr (.inl ⟨fun eq => side (congrArg Color.opponent eq), late⟩)
  · exact .inr (.inr (.inl (mt movable.mpr stuck)))
  · exact .inr (.inr (.inr (.inl (bare.mp kings))))
  refine .inr (.inr (.inr (.inr ?_)))
  have side : (pos a).sideToMove = c.opponent.opponent ↔ a.sideToMove = c.opponent := color_inj
  split at branches <;> rename_i turn
  · rw [if_pos (side.mp turn)]
    intro d leg
    exact stops.mp (branches _ (legal.mpr leg))
  rw [if_neg (mt side.mpr turn)]
  rw [exists_move] at branches
  obtain ⟨d, leg, stop⟩ := branches
  exact ⟨d, legal.mp leg, stops.mp stop⟩

/-- When the threshold is exact, a move that fails to win at the
    threshold passes the local upper-bound check. -/
private theorem stop_at_cutoff (bad : ¬ Good noKeys c p (cutoff c p) m) :
    Stops noKeys c (cutoff c) p m := by
  rw [good_iff] at bad
  refine ⟨.inr ?_, fun mat => bad (.inl mat)⟩
  by_cases small : tick p (cutoff c p) m < 100
  · have le : cutoff c (applyMove p m) ≤ tick p (cutoff c p) m := by
      apply Nat.le_of_not_gt
      intro lt
      exact bad (.inr ⟨small, rfl, (cutoff_iff (by omega)).mpr lt⟩)
    unfold tick at le
    split at le <;> rename_i h
    · rw [if_pos h]; omega
    rw [if_neg h]
    exact .inr le
  unfold tick at small
  split at small <;> rename_i h
  · omega
  rw [if_neg h]
  exact .inl (by omega)

/-- No finite table assumption. The exact reference clock itself
    satisfies every local upper-bound condition. -/
theorem valid_cutoff (a : Color) (r : Position) : UpperOK noKeys a (cutoff a) r := by
  by_cases big : 150 ≤ cutoff a r
  · exact .inl big
  by_cases late : r.sideToMove ≠ a ∧ 100 ≤ cutoff a r
  · exact .inr (.inl late)
  by_cases able : HasLegalMove r
  case neg => exact .inr (.inr (.inl able))
  by_cases alone : OnlyNonAdjacentKings r.board
  · exact .inr (.inr (.inr (.inl alone)))
  have small : cutoff a r < 150 := Nat.lt_of_not_ge big
  have no : wins noKeys a r (cutoff a r) ≠ true :=
    fun win => Nat.lt_irrefl _ ((cutoff_iff small).mp win)
  refine .inr (.inr (.inr (.inr ?_)))
  split <;> rename_i turn
  · intro d leg
    apply stop_at_cutoff
    intro good
    exact no (wins_spec.mpr (.inr ⟨small, .inl turn, able, alone,
      by rw [if_pos turn]; exact ⟨d, leg, good⟩⟩))
  apply Classical.byContradiction
  intro none
  apply no
  refine wins_spec.mpr (.inr ⟨small, .inr (Nat.lt_of_not_ge (fun h => late ⟨turn, h⟩)),
    able, alone, ?_⟩)
  rw [if_neg turn]
  intro d leg
  exact Classical.byContradiction fun bad => none ⟨d, leg, stop_at_cutoff bad⟩

private theorem flip_win {k : Nat} (win : wins noKeys c p k = true) :
    wins noKeys c.opponent (pos p) k = true := by
  by_cases mat : Mate c p
  · exact mate_wins (mated.mpr mat) _ _
  have small := ((wins_spec.mp win).resolve_left mat).1
  refine (cutoff_iff small).mpr (Nat.lt_of_not_ge fun le => ?_)
  have ok : ∀ a, UpperOK noKeys c (cutoff c.opponent ∘ pos) a := by
    simpa only [Color.opponent_opponent] using upper (valid_cutoff c.opponent)
  exact Bool.false_ne_true ((upper_sound noKeys c ok (p := p) le mat).symm.trans win)

theorem wins_iff {k : Nat} : wins noKeys c.opponent (pos p) k = true ↔ wins noKeys c p k = true :=
  ⟨fun yes => by simpa only [pos_pos, Color.opponent_opponent] using flip_win yes, flip_win⟩

end SolveChess.Reflect
