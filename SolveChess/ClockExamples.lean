import SolveChess.ClockProfile
import SolveChess.Examples

/-! # A complete clock and history classification of one queen ending -/

namespace SolveChess.Examples

open Frozen Square

-- White king c6, queen b5, black king a8. Black has only Ka7, then Qb7#.
private theorem only_ka7 (m : Move) (h : IsLegalMove claimState.position m) : m = move_Ka7 := by
  have hm := (mem_legalMoves_iff _ _).mpr h
  rw [show legalMoves claimState.position = [move_Ka7] by decide, List.mem_singleton] at hm
  exact hm

private theorem after_ka7_win (b : Blocked) : wins b .white afterKa7 99 = true := by
  refine wins_spec.mpr (.inr ⟨by decide, .inl rfl, ⟨qb7, by decide⟩, by decide, ?_⟩)
  rw [if_pos (show afterKa7.sideToMove = .white from rfl)]
  exact ⟨qb7, by decide, good_iff.mpr (.inl (by decide))⟩

private theorem queen_byte (b : Blocked) :
    Frozen.check b claimState.position (if b (positionKey afterKa7) then 0 else 249) = true := by
  have live : ¬ IsCheckmate claimState.position := claimState_ongoing.not_checkmate
  have step : IsLegalMove claimState.position move_Ka7 := by decide
  have no_mate (c : Color) : ¬ Mate c afterKa7 := fun m => after_Ka7_ongoing.not_checkmate m.1
  by_cases blocked : b (positionKey afterKa7) = true
  · have fail (c : Color) : wins b c claimState.position 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro w
      rcases wins_spec.mp w with mate | ⟨_, _, _, _, branch⟩
      · exact live mate.1
      have good : Good b c claimState.position 0 move_Ka7 := by
        split at branch
        · obtain ⟨m, hm, h⟩ := branch
          exact only_ka7 m hm ▸ h
        · exact branch _ step
      obtain ⟨_, free, _⟩ := (good_iff.mp good).resolve_left (no_mate c)
      exact Bool.noConfusion (blocked.symm.trans free)
    simp [Frozen.check, validByte, blocked, live, fail]
  have w : wins b .white claimState.position 98 = true := by
    refine wins_spec.mpr (.inr ⟨by decide, .inr (by decide), ⟨_, step⟩, by decide, ?_⟩)
    rw [if_neg (by decide)]
    intro a ha
    rw [only_ka7 a ha]
    exact good_iff.mpr (.inr ⟨by decide, Bool.eq_false_iff.mpr blocked, after_ka7_win b⟩)
  have fail : wins b .white claimState.position 99 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases wins_spec.mp h with mate | ⟨_, _, _, _, branch⟩
    · exact live mate.1
    rw [if_neg (by decide)] at branch
    have good := (good_iff.mp (branch _ step)).resolve_left (no_mate _)
    exact absurd good.1 (by decide)
  rw [if_neg blocked, Frozen.check, if_neg (by decide), if_neg live]
  change (wins b .white claimState.position 98 && !wins b .white claimState.position 99) = true
  simp [w, fail]

/-- For every input clock and history, White wins exactly when Black has
    neither an immediate claim nor one by declaring Ka7. Otherwise Black
    draws. This also accounts for automatic draws before Black can move. -/
theorem queen_all_histories (clock : Nat) (past : List PositionKey) :
    HasValue ⟨claimState.position, clock, past⟩
      (if clock ≤ 98 ∧ past.count (positionKey claimState.position) < 3 ∧
        past.count (positionKey afterKa7) < 2 then .whiteWins else .draw) := by
  let s : GameState := ⟨claimState.position, clock, past⟩
  have h := checked_value (queen_byte (freeze s)) s rfl rfl
  by_cases block : 2 ≤ past.count (positionKey afterKa7)
  · rw [if_neg (by omega)]
    rw [if_pos (show freeze s (positionKey afterKa7) = true from decide_eq_true block)] at h
    rw [decode_zero] at h
    exact h
  · rw [if_neg (show freeze s (positionKey afterKa7) ≠ true from
      fun eq => block (of_decide_eq_true eq))] at h
    change HasValue s (if clock + 150 < 249 ∧ past.count (positionKey claimState.position) < 3
      then .whiteWins else .draw) at h
    split at h
    · rw [if_pos (by omega)]
      exact h
    · rw [if_neg (by omega)]
      exact h

-- Two occurrences block a return but do not permit an immediate claim.
-- At clock 99, Black can declare Ka7. With three copies Black can claim now.
private def copies (n : Nat) : GameState :=
  { claimState with history := List.replicate n (positionKey claimState.position) }

private def blackReply (s : GameState) :=
  Frozen.defend (freeze s) .white (claimLimit s) s

#guard blackReply (copies 2) == .claimDrawWithMove move_Ka7
#guard blackReply (copies 3) == .claimDrawNow
#guard Frozen.value (copies 5) == .draw

-- Two earlier occurrences of the destination make Ka7 claimable even at zero.
private def blockedReply : GameState :=
  ⟨claimState.position, 0, [positionKey claimState.position, positionKey afterKa7,
    positionKey afterKa7]⟩

#guard blackReply blockedReply == .claimDrawWithMove move_Ka7
#guard encode (freeze blockedReply) blockedReply.position == 0
#guard Frozen.check (freeze blockedReply) blockedReply.position 0
#guard !Frozen.check (freeze blockedReply) blockedReply.position 249
#guard !Frozen.check (freeze blockedReply) blockedReply.position 252

-- Checkmate overrides both automatic draws. A claimable root can still win.
#guard Frozen.value beforeLimit == .whiteWins
#guard Frozen.value { beforeLimit with halfMoveClock := 150 } == .draw
#guard Frozen.value { beforeLimit with
  history := List.replicate 3 (positionKey beforeLimit.position) } == .whiteWins
#guard Frozen.value { beforeLimit with
  history := List.replicate 5 (positionKey beforeLimit.position) } == .draw
#guard Frozen.value { mateAtLimit with
  history := List.replicate 5 (positionKey mateAtLimit.position) } == .whiteWins
#guard encode (freeze mateAtLimit) mateAtLimit.position == 251
#guard Frozen.check (freeze claimState) claimState.position 249
#guard probe (freeze claimState) claimState.position 98 == 249
#guard probe (freeze mateAtLimit) mateAtLimit.position 150 == 251
#guard probe (fun _ => false) kingVsKingPos 0 == 0
#guard probe (fun _ => false) kingVsKingPos 97 == 0
#guard !Frozen.check (freeze claimState) claimState.position 250
#guard Frozen.value ⟨queenEnding b6 .black, 0, []⟩ == .draw
#guard Frozen.value ⟨kingVsKingPos, 0, []⟩ == .draw

-- The unused gap and the four reserved bytes are rejected for any position.
#guard (List.range 256).all fun n =>
  let byte := UInt8.ofNat n
  if 100 ≤ n ∧ n ≤ 149 ∨ 252 ≤ n then
    (decode byte .white 100 1).isNone && !Frozen.check (fun _ => false) initialPosition byte
  else (decode byte .white 100 1).isSome
#guard decode 99 .white 98 1 == some .whiteWins
#guard decode 99 .white 99 1 == some .draw
#guard decode 150 .white 149 1 == some .whiteWins
#guard decode 150 .white 150 1 == some .draw
#guard decode 250 .white 99 1 == some .blackWins
#guard decode 250 .white 100 1 == some .draw
#guard decode 251 .white 150 5 == some .blackWins

-- Audit the search, strategies and erased proofs separately.
/-- info: 'SolveChess.Frozen.test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.test

/-- info: 'SolveChess.Frozen.value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.value

/-- info: 'SolveChess.Frozen.attack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.attack

/-- info: 'SolveChess.Frozen.defend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.defend

/-- info: 'SolveChess.Frozen.encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.encode

/-- info: 'SolveChess.Frozen.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.check

/-- info: 'SolveChess.Frozen.decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Frozen.decode

/-- info: 'SolveChess.Frozen.probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.probe

/-- info: 'SolveChess.Frozen.attack_wins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.attack_wins

/-- info: 'SolveChess.Frozen.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.test_iff

/-- info: 'SolveChess.Frozen.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.solve

/-- info: 'SolveChess.Frozen.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.check_iff

/-- info: 'SolveChess.Frozen.decode_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frozen.decode_correct

/-- info: 'SolveChess.Examples.queen_all_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms queen_all_histories

end SolveChess.Examples
