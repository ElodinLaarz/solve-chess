import SolveChess.Bounds

/-! # Playing from checked bounds

`Frozen.attack` and `Frozen.defend` rerun the exhaustive search on every
move. The strategies here read the bounds instead. Each turn costs one
pass over the legal moves.

The proofs follow `FrozenPlay`. The winning side lowers a rank on every
move, so a key it relies on cannot reach a third occurrence. The defender
keeps the clock at or above the bound and claims when the search allowed it.
-/

namespace SolveChess.Bounds

open Frozen

variable {b : Blocked} {c : Color}

/-- The first legal move that passes a test. The default is used only
    where no legal move passes. -/
def choose (p : Position) (test : Move → Bool) : Move :=
  ((legalMoves p).find? test).getD ⟨Square.a1, Square.a1, none⟩

theorem choose_spec {p : Position} {test : Move → Bool}
    (h : ∃ m, IsLegalMove p m ∧ test m = true) :
    IsLegalMove p (choose p test) ∧ test (choose p test) = true := by
  unfold choose
  cases he : (legalMoves p).find? test with
  | none =>
    obtain ⟨m, hm, yes⟩ := h
    exact absurd yes (List.find?_eq_none.mp he m ((mem_legalMoves_iff _ _).mpr hm))
  | some m =>
    exact ⟨(mem_legalMoves_iff _ _).mp (List.mem_of_find?_eq_some he), List.find?_some he⟩

/-! ## Winning from a lower bound -/

/-- Play the first legal move that keeps the bound. The choice reads the
    position alone. -/
def attack (b : Blocked) (c : Color) (lo : Lower) : Strategy c :=
  fun s => .move (choose s.position fun m => decide (Keeps b c lo s.position m))

/-- Every move kept by the bounds lowers this rank. -/
def rank (lo : Lower) (p : Position) : Nat :=
  stateMeasure ⟨p, lo p - 1, []⟩

theorem rank_congr {lo : Lower} (r : Respects lo) {p q : Position}
    (eq : positionKey p = positionKey q) : rank lo p = rank lo q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  simp only [rank, stateMeasure, board, r p q eq]

/-- A key with a claim and a lower rank has appeared at most once, so
    reaching it cannot allow a repetition claim. -/
private structure Ready (b : Blocked) (c : Color) (lo : Lower) (s : GameState) : Prop where
  clock : s.halfMoveClock < lo s.position
  reps : repetitionCount s < 5
  now : s.position.sideToMove = c ∨ repetitionCount s < 3
  clear : ∀ q, 0 < lo q → rank lo q < rank lo s.position → b (positionKey q) = false →
    s.history.count (positionKey q) < 2

private theorem advance {lo : Lower} (r : Respects lo) {s : GameState} {m : Move}
    (rd : Ready b c lo s) (hm : IsLegalMove s.position m) (le : lo s.position ≤ 150)
    (kp : Keeps b c lo s.position m) (nm : ¬ Mate c (applyMove s.position m)) :
    Ready b c lo (stepState s m) ∧ ¬ CanClaimDrawAfter s m ∧
      rank lo (stepState s m).position < rank lo s.position := by
  obtain ⟨free, rest⟩ := kp.resolve_right nm
  have here := rd.clock
  have bound : tick s.position (lo s.position - 1) m ≤ lo (applyMove s.position m) - 1 ∧
      tick s.position s.halfMoveClock m < lo (applyMove s.position m) ∧
      tick s.position s.halfMoveClock m < 100 := by
    unfold tick
    split at rest <;> rename_i reset
    · simp only [if_pos reset]
      omega
    · simp only [if_neg reset]
      omega
  have drop : rank lo (applyMove s.position m) < rank lo s.position := by
    have dec : stateMeasure ⟨applyMove s.position m, tick s.position (lo s.position - 1) m, []⟩ <
        rank lo s.position :=
      stateMeasure_lt_of_legalMove (s := ⟨s.position, lo s.position - 1, []⟩)
        (show lo s.position - 1 < 150 by omega) hm
    refine Nat.lt_of_le_of_lt ?_ dec
    have first := bound.1
    simp only [rank, stateMeasure]
    omega
  have reps : repetitionCount (stepState s m) < 3 := by
    have count := rd.clear (applyMove s.position m) (Nat.zero_lt_of_lt bound.2.1) drop free
    change (positionKey (applyMove s.position m) :: s.history).count
      (positionKey (applyMove s.position m)) < 3
    rw [List.count_cons_self]
    omega
  refine ⟨⟨bound.2.1, Nat.lt_trans reps (by decide), .inr reps, ?_⟩,
    not_or.mpr ⟨Nat.not_le.mpr reps, Nat.not_le.mpr bound.2.2⟩, drop⟩
  intro x pos smaller openKey
  have ne : positionKey (applyMove s.position m) ≠ positionKey x := by
    intro eq
    exact Nat.ne_of_lt smaller (rank_congr r eq.symm)
  change (positionKey (applyMove s.position m) :: s.history).count (positionKey x) < 2
  rw [List.count_cons_of_ne ne]
  exact rd.clear x pos (Nat.lt_trans smaller drop) openKey

private theorem force {lo : Lower} (ok : ∀ p, LowerOK b c lo p) (r : Respects lo)
    {s : GameState} (rd : Ready b c lo s) : ForcesWin c (attack b c lo) s := by
  have win : wins b c s.position s.halfMoveClock = true := lower_sound b c ok rd.clock
  have here := rd.clock
  rcases ok s.position with zero | mate | ⟨le, turn, legal, _, moves⟩
  · omega
  · exact mate_end mate _
  have live : Ongoing s := by
    rintro ⟨_, h⟩
    cases h with
    | checkmate h => exact h.2 legal
    | stalemate h => exact h.2 legal
    | deadPosition h => exact not_dead win h
    | fivefoldRepetition _ h => exact Nat.not_le.mpr rd.reps h
    | seventyFiveMoveRule _ h => exact Nat.not_le.mpr (Nat.lt_of_lt_of_le rd.clock le) h
  by_cases side : s.position.sideToMove = c
  · rw [if_pos side] at moves
    obtain ⟨ha, kp⟩ := choose_spec (p := s.position)
      (test := fun m => decide (Keeps b c lo s.position m))
      (by obtain ⟨m, hm, kp⟩ := moves; exact ⟨m, hm, decide_eq_true kp⟩)
    refine .ownMove live side rfl ha ?_
    by_cases mate : Mate c (applyMove s.position
        (choose s.position fun m => decide (Keeps b c lo s.position m)))
    · exact mate_end mate _
    have next := advance r rd ha le (of_decide_eq_true kp) mate
    exact force ok r next.1
  · rw [if_neg side] at moves
    have next (a : Move) (ha : IsLegalMove s.position a) :=
      advance r rd ha le (moves a ha) (no_mate_after side)
    refine .oppTurn live (other side) ?_ (fun a ha claim => ((next a ha).2.1 claim).elim) ?_
    · intro claim
      have small := turn.resolve_left side
      exact (not_or.mpr ⟨Nat.not_le.mpr (rd.now.resolve_left side),
        Nat.not_le.mpr (by omega)⟩ claim).elim
    · intro a ha
      exact force ok r (next a ha).1
termination_by rank lo s.position
decreasing_by all_goals first | exact next.2.2 | exact (next a ha).2.2

/-- A lower bound above the clock gives a playable win. Every other key
    with a claim must have occurred at most once so far. The current key
    may have occurred up to four times. -/
theorem attack_wins {lo : Lower} (ok : ∀ p, LowerOK b c lo p) (r : Respects lo)
    {s : GameState} (clock : s.halfMoveClock < lo s.position)
    (reps : repetitionCount s < 5)
    (now : s.position.sideToMove = c ∨ repetitionCount s < 3)
    (seen : ∀ q, 0 < lo q → b (positionKey q) = false →
      positionKey q ≠ positionKey s.position → s.history.count (positionKey q) < 2) :
    ForcesWin c (attack b c lo) s := by
  refine force ok r ⟨clock, reps, now, fun q pos smaller free => seen q pos free ?_⟩
  intro eq
  exact Nat.ne_of_lt smaller (rank_congr r eq)

/-- With no earlier moves the history holds just the current key. -/
theorem attack_wins_fresh {lo : Lower} (ok : ∀ p, LowerOK b c lo p) (r : Respects lo)
    {p : Position} {k : Nat} (clock : k < lo p) :
    ForcesWin c (attack b c lo) ⟨p, k, [positionKey p]⟩ := by
  have one : repetitionCount ⟨p, k, [positionKey p]⟩ < 3 :=
    Nat.lt_of_le_of_lt List.count_le_length (by simp)
  refine attack_wins ok r clock (Nat.lt_trans one (by decide)) (.inr one) ?_
  intro q _ _ ne
  change [positionKey p].count (positionKey q) < 2
  exact Nat.lt_of_le_of_lt List.count_le_length (by simp)

/-! ## Defending from an upper bound -/

/-- The first legal move that stops the win. -/
def reply (b : Blocked) (c : Color) (hi : Upper) (p : Position) : Move :=
  choose p fun m => decide (Stops b c hi p m)

/-- Claim when the fixed set or the clock allows it. Otherwise play the
    stopping move, declaring it if it would allow a claim. -/
def defend (b : Blocked) (c : Color) (hi : Upper) (limit : Nat) : Strategy c.opponent :=
  fun s =>
    if Request b limit s then .claimDrawNow
    else if Request b limit (stepState s (reply b c hi s.position)) then
      .claimDrawWithMove (reply b c hi s.position)
    else .move (reply b c hi s.position)

private theorem hold {hi : Upper} (ok : ∀ p, UpperOK b c hi p) {limit : Nat} {s : GameState}
    (inc : Included b s) (bound : stateMeasure s ≤ limit)
    (valid : Request b limit s → CanClaimDrawNow s) (nm : ¬ Mate c s.position)
    (no : Ongoing s → hi s.position ≤ s.halfMoveClock ∨
      (s.position.sideToMove ≠ c ∧ Request b limit s)) :
    ForcesAtLeastDraw c.opponent (defend b c hi limit) s := by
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
  have after (a : Move) (ha : IsLegalMove s.position a)
      (le : hi s.position ≤ s.halfMoveClock) (st : Stops b c hi s.position a) :
      hi (stepState s a).position ≤ (stepState s a).halfMoveClock ∨
        Request b limit (stepState s a) := by
    rcases st.1 with blocked | rest
    · exact .inr (.inr ⟨blocked, step a ha⟩)
    change hi (applyMove s.position a) ≤ tick s.position s.halfMoveClock a ∨
      (100 ≤ tick s.position s.halfMoveClock a ∨ _)
    unfold tick
    split at rest <;> rename_i reset
    · simp only [if_pos reset]
      omega
    · simp only [if_neg reset]
      omega
  by_cases turn : s.position.sideToMove = c
  · have lose := (no live).resolve_right (fun h => h.1 turn)
    have all : ∀ m, IsLegalMove s.position m → Stops b c hi s.position m := by
      have small := live.halfMoveClock_lt
      rcases ok s.position with big | ⟨side, _⟩ | stuck | kings | rest
      · omega
      · exact (side turn).elim
      · exact (stuck live.hasLegalMove).elim
      · exact (noBare kings).elim
      · rwa [if_pos turn] at rest
    refine .oppTurn live (by rw [Color.opponent_opponent, turn])
      (fun _ => .inr rfl) (fun _ _ _ => .inr rfl) ?_
    intro a ha
    have st := all a ha
    refine hold ok (included_step inc a) (Nat.le_of_lt (step a ha))
      (request_step inc a) st.2 (fun _ => (after a ha lose st).imp_right (fun h => ⟨?_, h⟩))
    simp only [stepState, applyMove, turn]
    cases c <;> decide
  · by_cases claim : Request b limit s
    · exact .ownDrawNow live (other turn) (by simp [defend, claim]) (valid claim) (.inr rfl)
    have lose := (no live).resolve_right (fun h => claim h.2)
    have found : ∃ m, IsLegalMove s.position m ∧
        decide (Stops b c hi s.position m) = true := by
      have small := live.halfMoveClock_lt
      rcases ok s.position with big | ⟨_, big⟩ | stuck | kings | rest
      · omega
      · exact (claim (.inl (by omega))).elim
      · exact (stuck live.hasLegalMove).elim
      · exact (noBare kings).elim
      · rw [if_neg turn] at rest
        obtain ⟨m, hm, st⟩ := rest
        exact ⟨m, hm, decide_eq_true st⟩
    obtain ⟨ha, yes⟩ := choose_spec found
    have st : Stops b c hi s.position (reply b c hi s.position) := of_decide_eq_true yes
    change IsLegalMove s.position (reply b c hi s.position) at ha
    by_cases declare : Request b limit (stepState s (reply b c hi s.position))
    · refine .ownDrawWithMove live (other turn) ?_ ha (request_step inc _ declare) (.inr rfl)
      simp only [defend, if_neg claim, if_pos declare]
    refine .ownMove live (other turn) ?_ ha
      (hold ok (included_step inc _) (Nat.le_of_lt (step _ ha)) (request_step inc _) st.2
        (fun _ => .inl ((after _ ha lose st).resolve_right declare)))
    simp only [defend, if_neg claim, if_neg declare]
termination_by stateMeasure s
decreasing_by all_goals exact stateMeasure_lt_of_ongoing live ha

/-- An upper bound at or below the clock gives a playable defense. The
    fixed set may be any set of keys already seen twice. With the empty
    set the result holds for every history. -/
theorem defend_safe {hi : Upper} (ok : ∀ p, UpperOK b c hi p) {s : GameState}
    (inc : ∀ x, b x = true → 2 ≤ s.history.count x)
    (le : hi s.position ≤ s.halfMoveClock) (nm : ¬ Mate c s.position) :
    ForcesAtLeastDraw c.opponent (defend b c hi (claimLimit s)) s := by
  refine hold ok inc ?_ ?_ nm (fun _ => .inl le)
  · unfold claimLimit
    split <;> omega
  · rintro (clock | ⟨_, lt⟩)
    · exact .inr clock
    · unfold claimLimit at lt
      left
      split at lt <;> omega

/-- One upper bound per attacker settles a draw. -/
def draw {s : GameState} {white black : Upper}
    (okWhite : ∀ p, UpperOK (fun _ => false) .white white p)
    (okBlack : ∀ p, UpperOK (fun _ => false) .black black p)
    (leWhite : white s.position ≤ s.halfMoveClock) (leBlack : black s.position ≤ s.halfMoveClock)
    (nmWhite : ¬ Mate .white s.position) (nmBlack : ¬ Mate .black s.position) :
    SolutionFrom s :=
  .draw (defend (fun _ => false) .black black (claimLimit s))
    (defend_safe okBlack (fun _ h => by simp at h) leBlack nmBlack)
    (defend (fun _ => false) .white white (claimLimit s))
    (defend_safe okWhite (fun _ h => by simp at h) leWhite nmWhite)

end SolveChess.Bounds
