import SolveChess.Horizon.Continuation
import SolveChess.ClockProfile

/-! # Which opening lines can witness a forced win?

Choose the attacking move at the last clock where the position
still wins. Every reply, including a reply outside the tested
defense, has strictly smaller rank. No move can revisit a key,
and no attacking move can even offer the defender a return.
-/

namespace SolveChess.Horizon

open Frozen OpeningCertificate Bounds

variable {c : Color} {s : GameState} {m : Move} {p q : Position}

/-- A path filter that can be checked without knowing game values. -/
def Direct (c : Color) : GameState → List Move → Prop
  | _, [] => True
  | s, m :: ms =>
    let t := stepState s m
    positionKey t.position ∉ s.history ∧
    (s.position.sideToMove = c → ∀ d, IsLegalMove t.position d →
      positionKey (applyMove t.position d) ∉ t.history) ∧ Direct c t ms

/-- Give checkmate a rank strictly below any position with a move.
    This covers wins at clock 149 even when the last move is quiet. -/
private def level (c : Color) (p : Position) : Nat :=
  if HasLegalMove p then Frozen.rank noKeys c p + 1 else 0

private theorem level_key (eq : positionKey p = positionKey q) :
    level c p = level c q := by
  have same : HasLegalMove p ↔ HasLegalMove q :=
    exists_congr fun m => isLegalMove_iff_of_positionKey_eq eq m
  simp only [level, same, rank_congr eq]

private structure Track (c : Color) (s : GameState) : Prop where
  win : wins noKeys c s.position s.halfMoveClock = true
  lower : ∀ q : Position, positionKey q ∈ s.history → level c s.position ≤ level c q

private theorem Track.begin (win : ∃ f, ForcesWin c f initialState) : Track c initialState := by
  refine ⟨(Frozen.opening c).mpr win, ?_⟩
  intro q mem
  exact Nat.le_of_eq (level_key (List.mem_singleton.mp mem).symm)

private theorem goes_down (h : wins noKeys c s.position s.halfMoveClock = true)
    (legal : IsLegalMove s.position m)
    (chosen : s.position.sideToMove = c → Frozen.attack noKeys c s = .move m) :
    wins noKeys c (stepState s m).position (stepState s m).halfMoveClock = true ∧
      level c (stepState s m).position < level c s.position := by
  let k := latest noKeys c s.position 149
  have movable : HasLegalMove s.position := ⟨_, legal⟩
  have nm : ¬ Mate c s.position := fun mate => mate.1.2 movable
  have prior := (wins_spec.mp h).resolve_left nm
  obtain ⟨le, best⟩ := latest_spec (n := 149) h (by have := prior.1; omega)
  obtain ⟨lt, _, _, _, branches⟩ := (wins_spec.mp best).resolve_left nm
  have good : Good noKeys c s.position k m := by
    split at branches <;> rename_i turn
    · have eq : pick noKeys c s.position k true = m := Action.move.inj (chosen turn)
      rw [← eq]
      exact of_decide_eq_true (pick_spec (want := true)
        (by simpa only [decide_eq_true_eq] using branches)).2
    exact branches m legal
  let t := stepState s m
  have progress : wins noKeys c t.position t.halfMoveClock = true ∧
      level c t.position < level c s.position := by
    rw [level, level, if_pos movable]
    rcases good_iff.mp good with mate | ⟨early, _, win⟩
    · have stuck : ¬ HasLegalMove t.position := mate.1.2
      rw [if_neg stuck]
      exact ⟨mate_wins mate _ _, Nat.zero_lt_succ _⟩
    have clock : t.halfMoveClock ≤ tick s.position k m := by
      change tick s.position s.halfMoveClock m ≤ _
      unfold tick
      split
      · exact Nat.le_refl _
      · exact Nat.succ_le_succ le
    refine ⟨wins_mono win clock (fun _ e => e), ?_⟩
    split
    · apply Nat.succ_lt_succ
      have dec : stateMeasure ⟨t.position, tick s.position k m, []⟩ < Frozen.rank noKeys c s.position :=
        stateMeasure_lt_of_legalMove (s := ⟨s.position, k, []⟩) lt legal
      have bound : tick s.position k m ≤ latest noKeys c t.position 149 :=
        (latest_spec win (by omega)).1
      refine Nat.lt_of_le_of_lt ?_ dec
      simp only [Frozen.rank, stateMeasure]
      omega
    exact Nat.zero_lt_succ _
  exact progress

private theorem Track.advance (h : Track c s) (legal : IsLegalMove s.position m)
    (chosen : s.position.sideToMove = c → Frozen.attack noKeys c s = .move m) :
    Track c (stepState s m) ∧ positionKey (applyMove s.position m) ∉ s.history := by
  let t := stepState s m
  obtain ⟨win, drop⟩ := goes_down h.win legal chosen
  refine ⟨⟨win, ?_⟩, fun mem => Nat.not_le.mpr drop (h.lower t.position mem)⟩
  intro q mem
  rcases List.mem_cons.mp mem with eq | old
  · exact Nat.le_of_eq (level_key eq.symm)
  exact Nat.le_trans (Nat.le_of_lt drop) (h.lower _ old)

private theorem Track.path {ms : List Move} (h : Track c s) (path : LegalLine s ms)
    (plays : Permits c (Frozen.attack noKeys c) s ms) : Direct c s ms := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨next, fresh⟩ := h.advance path.1.2 plays.1
    refine ⟨fresh, fun turn d leg => ?_, ih next path.2 plays.2⟩
    exact (next.advance leg (fun bad => by simp [stepState, applyMove, turn] at bad)).2

theorem direct_win (win : ∃ f, ForcesWin c f initialState) :
    ∃ f, ForcesWin c f initialState ∧
      ∀ ms, LegalLine initialState ms → Permits c f initialState ms → Direct c initialState ms := by
  have yes := Frozen.test_iff.mpr win
  have empty : freeze initialState = noKeys := by
    funext x
    have h : initialState.history.count x ≤ 1 := List.count_le_length
    simp [freeze, noKeys, Nat.not_le.mpr (Nat.lt_succ_of_le h)]
  have force := attack_wins yes
  rw [empty] at force
  exact ⟨_, force, fun _ path plays => (Track.begin win).path path plays⟩

variable {g : Strategy c.opponent} {i n : Nat}

theorem Direct.append {ms rest : List Move} (first : Direct c s ms)
    (more : Direct c (ms.foldl stepState s) rest) : Direct c s (ms ++ rest) := by
  induction ms generalizing s with
  | nil => exact more
  | cons _ _ ih => exact ⟨first.1, first.2.1, ih first.2.2 more⟩

/-- Grow the filtered tree only on the chosen defense. The return
    test on attacking moves still considers every legal response. -/
inductive Kept (c : Color) (g : Strategy c.opponent) : Nat → GameState → Prop where
  | start : Kept c g 0 initialState
  | step {i : Nat} {s : GameState} (m : Move) (prior : Kept c g i s)
      (live : Ongoing s) (leg : IsLegalMove s.position m)
      (follows : s.position.sideToMove = c.opponent → g s = .move m)
      (fresh : Direct c s [m]) : Kept c g (i+1) (stepState s m)

theorem Kept.path (h : Kept c g i s) : ∃ ms : List Move, ms.length = i ∧
    LegalLine initialState ms ∧ Permits c.opponent g initialState ms ∧
    Direct c initialState ms ∧ ms.foldl stepState initialState = s := by
  induction h with
  | start => exact ⟨[], rfl, trivial, trivial, trivial, rfl⟩
  | step m _ live leg follows fresh ih =>
    obtain ⟨ms, rfl, path, plays, clean, rfl⟩ := ih
    exact ⟨ms ++ [m], by simp, path.append ⟨⟨live, leg⟩, trivial⟩,
      permitted_append plays ⟨follows, trivial⟩, clean.append fresh, by simp⟩

theorem Kept.guard (h : Kept c g i s) (guarded : Guards c g n initialState) (le : i ≤ n) :
    Guards c g (n-i) s := by
  obtain ⟨ms, rfl, path, plays, _, rfl⟩ := h.path
  exact guarded.after le path plays

theorem Kept.once (h : Kept c g i s) (x : PositionKey) : s.history.count x < 2 := by
  induction h with
  | start => exact Nat.lt_succ_of_le List.count_le_length
  | @step i t m _ _ _ _ fresh ih =>
    have free : positionKey (applyMove t.position m) ∉ t.history := fresh.1
    by_cases eq : positionKey (applyMove t.position m) = x
    · subst x
      simp only [stepState, List.count_cons_self, List.count_eq_zero_of_not_mem free]
      decide
    simpa only [stepState, List.count_cons_of_ne eq] using ih

theorem Kept.test (h : Kept c g i s) :
    Frozen.test s c = wins noKeys c s.position s.halfMoveClock := by
  have empty : freeze s = noKeys := by
    funext x
    simp [freeze, noKeys, Nat.not_le.mpr (h.once x)]
  have few : repetitionCount s < 2 := h.once _
  rw [Frozen.test, if_pos ⟨by omega, .inr (by omega)⟩, empty]

theorem Kept.previous (h : Kept c g i s) {x : PositionKey} (mem : x ∈ s.history) :
    ∃ j t, j ≤ i ∧ Kept c g j t ∧ positionKey t.position = x ∧
      stateMeasure s ≤ stateMeasure t := by
  induction h with
  | start => exact ⟨0, initialState, Nat.le_refl _, .start, (List.mem_singleton.mp mem).symm, Nat.le_refl _⟩
  | @step i t m prior live leg follows fresh ih =>
    rcases List.mem_cons.mp mem with eq | earlier
    · exact ⟨_, _, Nat.le_refl _, .step m prior live leg follows fresh, eq.symm, Nat.le_refl _⟩
    obtain ⟨j, u, le, seen, key, time⟩ := ih earlier
    exact ⟨_, _, Nat.le_succ_of_le le, seen, key,
      Nat.le_trans (Nat.le_of_lt (stateMeasure_lt_of_ongoing live leg)) time⟩

private theorem Kept.live (h : Kept c g i s) (noMate : ¬ Mate c s.position)
    (win : wins noKeys c s.position s.halfMoveClock = true) : Ongoing s := by
  obtain ⟨clock, _, ⟨m, leg⟩, _⟩ := (wins_spec.mp win).resolve_left noMate
  have few : repetitionCount s < 2 := h.once _
  have alive := not_dead win
  rintro ⟨_, done⟩
  cases done with
  | checkmate checked => exact checked.2 ⟨m, leg⟩
  | stalemate stuck => exact stuck.2 ⟨m, leg⟩
  | deadPosition dead => exact alive dead
  | fivefoldRepetition _ copies => omega
  | seventyFiveMoveRule _ late => omega

/-- Only leaves without a repetition or an offered return require
    a continuation. Use the ordinary empty-set search at their clock. -/
def Reduced (c : Color) (g : Strategy c.opponent) (n : Nat) : Prop :=
  ∀ s, Kept c g n s → Ongoing s → wins noKeys c s.position s.halfMoveClock ≠ true

private theorem transfer {t : GameState} (key : positionKey s.position = positionKey t.position)
    (earlier : stateMeasure t < stateMeasure s)
    (win : wins noKeys c t.position t.halfMoveClock = true) :
    wins noKeys c s.position s.halfMoveClock = true := by
  have board : s.position.board = t.position.board := congrArg PositionKey.board key
  simp only [stateMeasure, board] at earlier
  rw [wins_congr key]
  exact wins_mono win (by omega) (fun _ e => e)

/-- If some retained prefix loses, take one with the smallest level.
    The canonical winning move and every defensive choice lead down.
    Even a return outside the policy would lose at an earlier prefix
    with smaller level, contradicting minimality. -/
theorem Reduced.all (reduced : Reduced c g n) (guarded : Guards c g n initialState)
    (seen : Kept c g i s) (short : i ≤ n) :
    wins noKeys c s.position s.halfMoveClock ≠ true := by
  intro win
  induction height : level c s.position using Nat.strongRecOn generalizing i s with
  | ind _ ih =>
    have guardHere := seen.guard guarded short
    have live := seen.live guardHere.safe win
    by_cases endHere : i = n
    · subst i
      exact reduced s seen live win
    have avoid (u : GameState) (time : stateMeasure u < stateMeasure s)
        (next : wins noKeys c u.position u.halfMoveClock = true)
        (drop : level c u.position < level c s.position) :
        positionKey u.position ∉ s.history := by
      intro mem
      obtain ⟨j, t, le, prior, key, before⟩ := seen.previous mem
      rw [← level_key key, height] at drop
      exact ih _ drop prior (Nat.le_trans le short)
        (transfer key (Nat.lt_of_lt_of_le time before) next) rfl
    have move : ∃ m, IsLegalMove s.position m ∧
        (s.position.sideToMove = c → Frozen.attack noKeys c s = .move m) ∧
        (s.position.sideToMove = c.opponent → g s = .move m) := by
      by_cases turn : s.position.sideToMove = c
      · have nm := guardHere.safe
        have limit := ((wins_spec.mp win).resolve_left nm).1
        have best := (latest_spec (n := 149) win (by omega)).2
        obtain ⟨_, _, _, _, branches⟩ := (wins_spec.mp best).resolve_left nm
        rw [if_pos turn] at branches
        have legal := (pick_spec (b := noKeys) (c := c) (p := s.position)
          (k := latest noKeys c s.position 149) (want := true)
          (by simpa only [decide_eq_true_eq] using branches)).1
        exact ⟨_, legal, fun _ => rfl, fun bad => by simp [turn] at bad⟩
      obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
      rw [eq] at guardHere
      have pick := guardHere.2 live
      rw [if_neg turn] at pick
      obtain ⟨m, plays, leg, _⟩ := pick
      exact ⟨m, leg, fun h => (turn h).elim, fun _ => plays⟩
    obtain ⟨m, leg, ours, theirs⟩ := move
    obtain ⟨next, drop⟩ := goes_down win leg ours
    have time := stateMeasure_lt_of_ongoing live leg
    have path : Direct c s [m] := by
      refine ⟨avoid _ time next drop, fun turn d valid => ?_, trivial⟩
      have opp : (stepState s m).position.sideToMove ≠ c := by simp [stepState, applyMove, turn]
      obtain ⟨after, less⟩ := goes_down next valid (fun bad => (opp bad).elim)
      have nm : ¬ Mate c (stepState s m).position := fun mate => mate.1.2 ⟨_, valid⟩
      have lim := ((wins_spec.mp next).resolve_left nm).1
      have later := stateMeasure_lt_of_legalMove lim valid
      intro mem
      rcases List.mem_cons.mp mem with same | earlier
      · exact Nat.ne_of_lt less (level_key same)
      exact avoid _ (Nat.lt_trans later time) after (Nat.lt_trans less drop) earlier
    rw [height] at drop
    exact ih _ drop (.step m seen live leg theirs path) (by omega) next rfl

theorem Reduced.safe (reduced : Reduced c g n) (guarded : Guards c g n initialState) :
    ForcesAtLeastDraw c.opponent (restart c) initialState := by
  apply restart_safe
  rw [Kept.test (g := g) .start]
  exact reduced.all guarded .start (Nat.zero_le _)

end SolveChess.Horizon
