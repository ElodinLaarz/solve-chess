import SolveChess.Frozen

/-! # From frozen search to playable strategies

For the winning direction take the latest winning clock, as in Seven's
non-repetition argument (see HISTORY.md for the reference). A strict decrease in rank prevents the strategy
from encountering a newly claimable key. For the converse, a claim that
was already available in the frozen search stays available in real play.
-/

namespace SolveChess.Frozen

variable {b : Blocked} {c : Color} {s : GameState} {m : Move}

private theorem other {a : Color} (ne : a ≠ c) : a = c.opponent := by
  cases a <;> cases c <;> first | rfl | contradiction

private theorem mate_end (h : Mate c s.position) (strat : Strategy c) :
    ForcesWin c strat s :=
  .terminal (.checkmate h.1) (congrArg winnerOf h.2)

private theorem no_mate_after (side : s.position.sideToMove ≠ c) :
    ¬ Mate c (applyMove s.position m) := by
  intro h
  exact side (by simpa only [applyMove, Color.opponent_opponent] using h.2)

/-- On a winning path, any unblocked key below the current rank has
    appeared at most once. Reaching such a key cannot enable a claim. -/
private structure Ready (b : Blocked) (c : Color) (s : GameState) : Prop where
  win : wins b c s.position (latest b c s.position 149) = true
  clock : s.halfMoveClock ≤ latest b c s.position 149
  reps : repetitionCount s < 5
  now : s.position.sideToMove = c ∨ repetitionCount s < 3
  clear : ∀ q, rank b c q < rank b c s.position → b (positionKey q) = false →
    s.history.count (positionKey q) < 2

private theorem advance (r : Ready b c s) (hm : IsLegalMove s.position m)
    (good : Good b c s.position (latest b c s.position 149) m)
    (lt : latest b c s.position 149 < 150)
    (nm : ¬ Mate c (applyMove s.position m)) :
    Ready b c (stepState s m) ∧ ¬ CanClaimDrawAfter s m ∧
      rank b c (stepState s m).position < rank b c s.position := by
  let k := latest b c s.position 149
  let p := applyMove s.position m
  obtain ⟨small, free, win⟩ := (good_iff.mp good).resolve_left nm
  obtain ⟨bound, last⟩ := latest_spec (n := 149) win (by omega)
  have drop : rank b c p < rank b c s.position := by
    have dec : stateMeasure ⟨p, tick s.position k m, []⟩ < rank b c s.position :=
      stateMeasure_lt_of_legalMove (s := ⟨s.position, k, []⟩) lt hm
    refine Nat.lt_of_le_of_lt ?_ dec
    change tick s.position k m ≤ latest b c p 149 at bound
    simp only [rank, stateMeasure]
    omega
  have clock : (stepState s m).halfMoveClock ≤ tick s.position k m := by
    change tick s.position s.halfMoveClock m ≤ _
    unfold tick
    split
    · exact Nat.le_refl _
    · exact Nat.succ_le_succ r.clock
  have reps : repetitionCount (stepState s m) < 3 := by
    have count := r.clear p drop free
    change (positionKey p :: s.history).count (positionKey p) < 3
    rw [List.count_cons_self]
    omega
  refine ⟨⟨last, Nat.le_trans clock bound, Nat.lt_trans reps (by decide), .inr reps, ?_⟩,
    not_or.mpr ⟨Nat.not_le.mpr reps, Nat.not_le.mpr (Nat.lt_of_le_of_lt clock small)⟩, drop⟩
  intro q smaller openKey
  have ne : positionKey p ≠ positionKey q := by
    intro eq
    exact Nat.ne_of_lt smaller (rank_congr eq.symm)
  change (positionKey p :: s.history).count (positionKey q) < 2
  rw [List.count_cons_of_ne ne]
  exact r.clear q (Nat.lt_trans smaller drop) openKey

private theorem force {s : GameState} (r : Ready b c s) : ForcesWin c (attack b c) s := by
  rcases wins_spec.mp r.win with mate | ⟨lt, now, legal, _, branches⟩
  · exact mate_end mate _
  have live : Ongoing s := by
    rintro ⟨_, h⟩
    cases h with
    | checkmate h => exact h.2 legal
    | stalemate h => exact h.2 legal
    | deadPosition h => exact not_dead r.win h
    | fivefoldRepetition _ h => exact Nat.not_le.mpr r.reps h
    | seventyFiveMoveRule _ h => exact Nat.not_le.mpr (Nat.lt_of_le_of_lt r.clock lt) h
  by_cases turn : s.position.sideToMove = c
  · rw [if_pos turn] at branches
    let a := pick b c s.position (latest b c s.position 149) true
    obtain ⟨ha, good⟩ := pick_spec (b := b) (c := c) (p := s.position)
      (k := latest b c s.position 149) (want := true)
      (by simpa only [decide_eq_true_eq] using branches)
    refine .ownMove live turn rfl ha ?_
    by_cases mate : Mate c (applyMove s.position a)
    · exact mate_end mate _
    have next := advance r ha (of_decide_eq_true good) lt mate
    exact force next.1
  · rw [if_neg turn] at branches
    have next (a : Move) (ha : IsLegalMove s.position a) :=
      advance r ha (branches a ha) lt (no_mate_after turn)
    refine .oppTurn live (other turn) ?_ (fun a ha claim => ((next a ha).2.1 claim).elim) ?_
    · intro claim
      exact (not_or.mpr ⟨Nat.not_le.mpr (r.now.resolve_left turn),
        Nat.not_le.mpr (Nat.lt_of_le_of_lt r.clock (now.resolve_left turn))⟩ claim).elim
    · intro a ha
      exact force (next a ha).1
termination_by rank b c s.position
decreasing_by all_goals first | exact next.2.2 | exact (next a ha).2.2

/-- Every positive answer supplies a playable winning strategy.
    The fixed set is computed once from the input state. -/
theorem attack_wins (yes : test s c = true) : ForcesWin c (attack (freeze s) c) s := by
  unfold test at yes
  split at yes
  · rename_i ok
    by_cases mate : Mate c s.position
    · exact mate_end mate _
    have bound := ((wins_spec.mp yes).resolve_left mate).1
    obtain ⟨le, win⟩ := latest_spec (n := 149) yes (by omega)
    refine force ⟨win, le, ok.1, ok.2, ?_⟩
    intro p _ free
    simpa [freeze] using free
  · exact mate_end (of_decide_eq_true yes) _

/-- A blocked destination stays claimable along every legal continuation. -/
private def Included (b : Blocked) (s : GameState) : Prop :=
  ∀ x, b x = true → 2 ≤ s.history.count x

private theorem included_step (h : Included b s) (a : Move) : Included b (stepState s a) :=
  fun x hx => Nat.le_trans (h x hx) List.count_le_count_cons

private theorem request_step {limit : Nat} (inc : Included b s) (a : Move)
    (req : Request b limit (stepState s a)) : CanClaimDrawAfter s a := by
  rcases req with clock | ⟨blocked, _⟩
  · exact .inr clock
  left
  simp only [repetitionCount, stepState, List.count_cons_self]
  exact Nat.succ_le_succ (inc _ blocked)

private theorem escape {limit : Nat} (drop : stateMeasure (stepState s m) < limit)
    (bad : ¬ Good b c s.position s.halfMoveClock m) :
    ¬ Mate c (stepState s m).position ∧
      (wins b c (stepState s m).position (stepState s m).halfMoveClock ≠ true ∨
       Request b limit (stepState s m)) := by
  rw [good_iff] at bad
  refine ⟨fun h => bad (.inl h), ?_⟩
  by_cases unclaimed : Request b limit (stepState s m)
  · exact .inr unclaimed
  left
  intro win
  have free : b (positionKey (applyMove s.position m)) = false := by
    cases eq : b (positionKey (applyMove s.position m)) with
    | false => rfl
    | true =>
      exact (unclaimed (.inr ⟨eq, drop⟩)).elim
  exact bad (.inr ⟨Nat.lt_of_not_ge (fun h => unclaimed (.inl h)), free, win⟩)

private theorem defend_safe {limit : Nat} {s : GameState} (inc : Included b s)
    (bound : stateMeasure s ≤ limit) (valid : Request b limit s → CanClaimDrawNow s)
    (nm : ¬ Mate c s.position)
    (no : Ongoing s → wins b c s.position s.halfMoveClock ≠ true ∨
      (s.position.sideToMove ≠ c ∧ Request b limit s)) :
    ForcesAtLeastDraw c.opponent (defend b c limit) s := by
  by_cases done : ∃ o, AutomaticOutcome s o
  · obtain ⟨o, ho⟩ := done
    refine .terminal ho ?_
    cases ho with
    | checkmate h => exact .inl (congrArg winnerOf (other (fun eq => nm ⟨h, eq⟩)))
    | _ => exact .inr rfl
  have live : Ongoing s := done
  have step (a : Move) (ha : IsLegalMove s.position a) : stateMeasure (stepState s a) < limit :=
    Nat.lt_of_lt_of_le (stateMeasure_lt_of_ongoing live ha) bound
  have noBare : ¬ OnlyNonAdjacentKings s.position.board :=
    fun h => live.not_deadPosition h.dead
  by_cases turn : s.position.sideToMove = c
  · have lose := (no live).resolve_right (fun h => h.1 turn)
    refine .oppTurn live (by rw [Color.opponent_opponent, turn])
      (fun _ => .inr rfl) (fun _ _ _ => .inr rfl) ?_
    intro a ha
    have bad : ¬ Good b c s.position s.halfMoveClock a := by
      intro good
      exact lose (wins_spec.mpr (.inr ⟨live.halfMoveClock_lt, .inl turn,
        live.hasLegalMove, noBare, by rw [if_pos turn]; exact ⟨a, ha, good⟩⟩))
    obtain ⟨mate, out⟩ := escape (step a ha) bad
    refine defend_safe (included_step inc a) (Nat.le_of_lt (step a ha))
      (request_step inc a) mate (fun _ => out.imp_right (fun h => ⟨?_, h⟩))
    simp only [stepState, applyMove, turn]
    cases c <;> decide
  · by_cases claim : Request b limit s
    · exact .ownDrawNow live (other turn) (by simp [defend, claim]) (valid claim) (.inr rfl)
    have lose := (no live).resolve_right (fun h => claim h.2)
    have failure : ∃ m, IsLegalMove s.position m ∧
        decide (Good b c s.position s.halfMoveClock m) = false := by
      apply Classical.byContradiction
      intro none
      refine lose (wins_spec.mpr (.inr ⟨live.halfMoveClock_lt,
        .inr (Nat.lt_of_not_ge (fun h => claim (.inl h))), live.hasLegalMove, noBare, ?_⟩))
      rw [if_neg turn]
      intro a ha
      exact Classical.byContradiction (fun h => none ⟨a, ha, decide_eq_false h⟩)
    let a := pick b c s.position s.halfMoveClock false
    obtain ⟨ha, bad⟩ := pick_spec failure
    by_cases declare : Request b limit (stepState s a)
    · refine .ownDrawWithMove live (other turn) ?_ ha (request_step inc a declare) (.inr rfl)
      unfold a at declare
      simp only [defend, if_neg claim, if_pos declare]
    obtain ⟨mate, out⟩ := escape (step a ha) (of_decide_eq_false bad)
    refine .ownMove live (other turn) ?_ ha
      (defend_safe (included_step inc a) (Nat.le_of_lt (step a ha)) (request_step inc a)
        mate (fun _ => .inl (out.resolve_right declare)))
    unfold a at declare
    simp only [defend, if_neg claim, if_neg declare]
termination_by stateMeasure s
decreasing_by all_goals exact stateMeasure_lt_of_ongoing live ha

/-- Failure supplies a strategy against every attacking strategy, including
    strategies that inspect the full game history. -/
theorem refute_win (no : test s c ≠ true) :
    ForcesAtLeastDraw c.opponent (defend (freeze s) c (claimLimit s)) s := by
  refine defend_safe (fun x hx => of_decide_eq_true hx) ?_ ?_ ?_ ?_
  · unfold claimLimit
    split <;> omega
  · rintro (clock | ⟨_, lt⟩)
    · exact .inr clock
    · unfold claimLimit at lt
      left
      split at lt <;> omega
  · intro mate
    apply no
    unfold test
    split
    · exact mate_wins mate _ _
    · exact decide_eq_true mate
  · intro live
    unfold test at no
    split at no
    · exact .inl no
    · rename_i bad
      have h := not_or.mp (fun side => bad ⟨live.repetitionCount_lt, side⟩)
      have rep := Nat.le_of_not_lt h.2
      refine .inr ⟨h.1, .inr ⟨decide_eq_true ?_, ?_⟩⟩
      · change 2 ≤ repetitionCount s
        omega
      · simp [claimLimit, rep]

/-- The frozen computation is exact for every state, including roots with
    immediate or declared claims and roots that are already terminal. -/
theorem test_iff : test s c = true ↔ ∃ f, ForcesWin c f s := by
  refine ⟨fun h => ⟨_, attack_wins h⟩, ?_⟩
  rintro ⟨f, win⟩
  by_cases h : test s c = true
  · exact h
  have safe := refute_win h
  cases c with
  | white =>
    obtain ⟨o, _, w, d⟩ := guarantees_vs_guarantees win safe
    rcases d with d | d <;> cases w <;> contradiction
  | black =>
    obtain ⟨o, _, d, w⟩ := guarantees_vs_guarantees safe win
    rcases d with d | d <;> cases w <;> contradiction

/-- An executable reference solver. The full search is infeasible at the
    opening. Evaluation is practical only for small continuations. -/
def solve (s : GameState) : SolutionFrom s :=
  if w : test s .white then
    .whiteWins (attack (freeze s) .white) (attack_wins w)
  else if b : test s .black then
    .blackWins (attack (freeze s) .black) (attack_wins b)
  else
    .draw (defend (freeze s) .black (claimLimit s)) (refute_win b)
      (defend (freeze s) .white (claimLimit s)) (refute_win w)

def strong : StrongSolution := fun s _ => solve s

/-- An equivalent outcome computation, with no proofs in its definition. -/
def value (s : GameState) : Outcome :=
  if test s .white then .whiteWins
  else if test s .black then .blackWins
  else .draw

theorem correct (s : GameState) : HasValue s (value s) := by
  have same : (solve s).outcome = value s := by
    unfold solve value
    split <;> first | rfl | split <;> rfl
  rw [← same]
  exact (solve s).hasValue

/-- At the opening the fixed set is empty. -/
theorem opening (c : Color) :
    wins (fun _ => false) c initialPosition 0 = true ↔ ∃ f, ForcesWin c f initialState := by
  rw [← test_iff]
  have empty : freeze initialState = fun _ => false := by
    funext x
    have h : initialState.history.count x ≤ 1 := List.count_le_length
    simp [freeze, Nat.not_le.mpr (Nat.lt_succ_of_le h)]
  have lt : repetitionCount initialState < 3 :=
    Nat.lt_of_le_of_lt List.count_le_length (by decide)
  rw [test, if_pos ⟨Nat.lt_trans lt (by decide), .inr lt⟩, empty]
  rfl

/-- Any forced win has a strategy that reads just the position at play
    time. The strategy itself may depend on the initial history. -/
theorem positional_win {f : Strategy c} (win : ForcesWin c f s) :
    ∃ move : Position → Move, ForcesWin c (fun t => .move (move t.position)) s :=
  ⟨fun p => pick (freeze s) c p (latest (freeze s) c p 149) true,
    attack_wins (test_iff.mpr ⟨f, win⟩)⟩

/-- For a non-losing strategy, position and clock suffice at play time,
    even when the strategy must claim a draw. -/
theorem positional_defense {f : Strategy c} (safe : ForcesAtLeastDraw c f s) :
    ∃ act : Position → Nat → Action,
      ForcesAtLeastDraw c (fun t => act t.position t.halfMoveClock) s := by
  have no : test s c.opponent ≠ true := by
    intro yes
    have win := attack_wins yes
    cases c with
    | white =>
      obtain ⟨o, _, d, w⟩ := guarantees_vs_guarantees safe win
      rcases d with d | d <;> cases w <;> contradiction
    | black =>
      obtain ⟨o, _, w, d⟩ := guarantees_vs_guarantees win safe
      rcases d with d | d <;> cases w <;> contradiction
  refine ⟨fun p k => defend (freeze s) c.opponent (claimLimit s) ⟨p, k, []⟩, ?_⟩
  have h := refute_win no
  rw [Color.opponent_opponent] at h
  exact h

end SolveChess.Frozen
