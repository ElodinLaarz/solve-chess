import SolveChess.Horizon.Direct

/-! # Playing the filtered opening

Follow the proposed player on retained prefixes. Take an offered
return instead of continuing the opening, then use the reference
defense on the actual history. A second occurrence by itself never
authorizes a claim here.
-/

namespace SolveChess.Horizon

open Frozen OpeningCertificate Bounds

variable {c : Color} {g : Strategy c.opponent} {i n : Nat} {s t : GameState} {m : Move}

def again (s : GameState) : Bool :=
  !once s

theorem again_iff : again s = true ↔ ∃ x ∈ s.history, 2 ≤ s.history.count x := by
  have eq (x : PositionKey) : sameKey x = fun y => y == x := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [sameKey_iff, beq_iff_eq, eq_comm]
  simp [again, once, List.all_eq_false, eq, List.count, List.countP_eq_length_filter]

def returns (s : GameState) (m : Move) : Bool :=
  s.history.any (sameKey (positionKey (applyMove s.position m)))

theorem returns_iff : returns s m = true ↔ positionKey (applyMove s.position m) ∈ s.history := by
  simp [returns, List.any_eq_true, sameKey_iff]

def returnMove (s : GameState) : Option Move :=
  (fastLegalMoves s.position).find? (returns s)

def avoid (c : Color) (g : Strategy c.opponent) (n : Nat) : Strategy c.opponent := fun s =>
  if again s || s.history.length > n+1 || s.position.sideToMove == c then restart c s
  else match returnMove s with
    | some m => .move m
    | none => if s.history.length < n+1 then g s else restart c s

theorem again_step (h : again s = true) (a : Move) : again (stepState s a) = true := by
  obtain ⟨x, mem, two⟩ := again_iff.mp h
  exact again_iff.mpr ⟨x, List.mem_cons_of_mem _ mem,
    Nat.le_trans two List.count_le_count_cons⟩

theorem again_now (mem : positionKey (applyMove s.position m) ∈ s.history) :
    again (stepState s m) = true := by
  apply again_iff.mpr
  refine ⟨_, List.mem_cons_self, ?_⟩
  simp only [stepState, List.count_cons_self]
  exact Nat.succ_le_succ (List.count_pos_iff.mpr mem)

theorem Kept.new (h : Kept c g i s) : again s = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x, _, two⟩ := again_iff.mp yes
  exact Nat.not_le.mpr (h.once x) two

theorem Kept.size (h : Kept c g i s) : s.history.length = i+1 := by
  induction h with
  | start => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Kept.no_offer (h : Kept c g i s) (turn : s.position.sideToMove = c.opponent) :
    returnMove s = none := by
  cases h with
  | start => decide +kernel
  | @step j u a prior live leg play clean =>
    have before : u.position.sideToMove = c := by
      simpa only [stepState, applyMove, Color.opponent_opponent] using
        congrArg Color.opponent turn
    apply List.find?_eq_none.mpr
    intro d mem yes
    exact clean.2.1 before d ((mem_fastLegalMoves_iff _ _).mp mem) (returns_iff.mp yes)

def Agrees (c : Color) (g f : Strategy c.opponent) (n : Nat) : Prop :=
  ∀ i s, i < n → Kept c g i s → s.position.sideToMove = c.opponent → f s = g s

theorem avoid_agrees : Agrees c g (avoid c g n) n := by
  intro i s short kept turn
  simp [avoid, kept.size, kept.new, turn, kept.no_offer turn, show i+1 < n+1 by omega,
    show ¬ i+1 > n+1 by omega]

theorem Agrees.necessary {f : Strategy c.opponent} (agree : Agrees c g f n)
    (safe : ForcesAtLeastDraw c.opponent f initialState) : Reduced c g n := by
  have all {i s} (h : Kept c g i s) (le : i ≤ n) : ForcesAtLeastDraw c.opponent f s := by
    induction h with
    | start => exact safe
    | @step j u a prior live leg play _ ih =>
      exact restrict (ms := [a]) (ih (by omega)) ⟨⟨live, leg⟩, trivial⟩
        ⟨fun turn => (agree _ _ le prior turn).trans (play turn), trivial⟩
  intro s kept _
  rw [← kept.test]
  exact cannot_win (all kept (Nat.le_refl _))

private theorem keep {d : Color} {f r : Strategy d} {P : Outcome → Prop}
    (valid : GameState → Prop) (now : valid s)
    (step : ∀ t, valid t → ∀ a, valid (stepState t a))
    (same : ∀ t, valid t → f t = r t) (safe : Guarantees d f P s) : Guarantees d r P s := by
  induction safe with
  | terminal done ok => exact .terminal done ok
  | ownDrawNow live turn act claim ok => exact .ownDrawNow live turn ((same _ now).symm.trans act) claim ok
  | ownDrawWithMove live turn act leg claim ok =>
    exact .ownDrawWithMove live turn ((same _ now).symm.trans act) leg claim ok
  | ownMove live turn act leg _ ih =>
    exact .ownMove live turn ((same _ now).symm.trans act) leg (ih (step _ now _))
  | oppTurn live turn im later _ ih =>
    exact .oppTurn live turn im later (fun a leg => ih a leg (step _ now a))

private theorem after_return (guarded : Guards c g n initialState)
    (ok : Reduced c g n) (seen : Kept c g i s) (le : i ≤ n)
    (mem : positionKey t.position ∈ s.history)
    (earlier : stateMeasure t < stateMeasure s) (dup : again t = true) :
    ForcesAtLeastDraw c.opponent (avoid c g n) t := by
  obtain ⟨j, u, len, old, key, time⟩ := seen.previous mem
  have no := ok.all guarded old (Nat.le_trans len le)
  have board : u.position.board = t.position.board := congrArg PositionKey.board key
  have clock : u.halfMoveClock ≤ t.halfMoveClock := by
    have before := Nat.lt_of_lt_of_le earlier time
    simp only [stateMeasure, board] at before
    omega
  rw [wins_congr key] at no
  have blocked : Frozen.test t c ≠ true := by
    intro win
    apply no
    unfold Frozen.test at win
    split at win
    · exact wins_mono win clock (fun _ _ => rfl)
    exact mate_wins (of_decide_eq_true win) _ _
  exact keep (fun u => again u = true) dup (fun _ yes a => again_step yes a)
    (fun u yes => by simp [avoid, yes]) (restart_safe blocked)

private theorem ended (nm : ¬ Mate c s.position) (stop : ¬ Ongoing s) :
    ForcesAtLeastDraw c.opponent g s := by
  have done : ∃ o, AutomaticOutcome s o := Classical.not_not.mp stop
  obtain ⟨_, result⟩ := done
  refine .terminal result ?_
  cases result with
  | checkmate mate =>
    exact .inl (congrArg winnerOf (Frozen.other (fun eq => nm ⟨mate, eq⟩)))
  | _ => exact .inr rfl

private theorem offered (guarded : Guards c g n initialState) (ok : Reduced c g n)
    (seen : Kept c g i s) (short : i < n) (live : Ongoing s)
    (turn : s.position.sideToMove = c) (leg : IsLegalMove s.position m)
    (fresh : again (stepState s m) = false) {d : Move}
    (pick : returnMove (stepState s m) = some d) :
    ForcesAtLeastDraw c.opponent (avoid c g n) (stepState s m) := by
  let u := stepState s m
  have valid : IsLegalMove u.position d :=
    (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some pick)
  have raw := List.find?_some pick
  have hit : positionKey (applyMove u.position d) ∈ u.history :=
    returns_iff.mp raw
  by_cases go : Ongoing u
  · have side : u.position.sideToMove = c.opponent := by simp [u, stepState, applyMove, turn]
    refine .ownMove go side ?_ valid ?_
    · change avoid c g n u = _
      change again u = false at fresh
      change returnMove u = some d at pick
      have len : u.history.length = i+2 := congrArg Nat.succ seen.size
      simp [avoid, fresh, pick, side, len, show ¬ i+2 > n+1 by omega]
    · refine after_return guarded ok seen (Nat.le_of_lt short) ?_
        (Nat.lt_trans (stateMeasure_lt_of_ongoing go valid)
          (stateMeasure_lt_of_ongoing live leg)) (again_now hit)
      rcases List.mem_cons.mp hit with eq | mem
      · have wrong : u.position.sideToMove.opponent = u.position.sideToMove :=
          congrArg PositionKey.sideToMove eq
        exact (Color.opponent_ne_self _ wrong).elim
      exact mem
  exact ended (fun mate => mate.1.2 ⟨d, valid⟩) go

private theorem at_end (guarded : Guards c g n initialState) (ok : Reduced c g n)
    (seen : Kept c g n s) : ForcesAtLeastDraw c.opponent (avoid c g n) s := by
  have no : Frozen.test s c ≠ true := by
    rw [seen.test]
    exact ok.all guarded seen (Nat.le_refl _)
  refine keep (fun t => t = s ∨ n+1 < t.history.length) (.inl rfl) ?_ ?_ (restart_safe no)
  · intro t cond a
    right
    change n+1 < t.history.length + 1
    rcases cond with rfl | later
    · rw [seen.size]; omega
    omega
  · intro t cond
    rcases cond with rfl | later
    · by_cases turn : t.position.sideToMove = c
      · simp [avoid, turn]
      · simp [avoid, seen.new, seen.size, turn, seen.no_offer (opponent turn)]
    simp [avoid, later]

theorem Reduced.play (ok : Reduced c g n) (guarded : Guards c g n initialState)
    (seen : Kept c g i s) (le : i ≤ n) : ForcesAtLeastDraw c.opponent (avoid c g n) s := by
  generalize size : n-i = k
  induction k generalizing i s with
  | zero =>
    have eq : i = n := by omega
    subst i
    exact at_end guarded ok seen
  | succ k ih =>
    have short : i < n := by omega
    have here := seen.guard guarded le
    by_cases live : Ongoing s
    case neg => exact ended here.safe live
    have go (a : Move) (leg : IsLegalMove s.position a)
        (act : s.position.sideToMove = c.opponent → g s = .move a) :
        ForcesAtLeastDraw c.opponent (avoid c g n) (stepState s a) := by
      by_cases mem : positionKey (applyMove s.position a) ∈ s.history
      · exact after_return guarded ok seen le mem (stateMeasure_lt_of_ongoing live leg) (again_now mem)
      have fresh : again (stepState s a) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨x, _, two⟩ := again_iff.mp yes
        have count : 2 ≤ (stepState s a).history.count x := two
        by_cases eq : positionKey (applyMove s.position a) = x
        · subst x
          simp [stepState, List.count_eq_zero_of_not_mem mem] at count
        simp only [stepState, List.count_cons_of_ne eq] at count
        exact Nat.not_le.mpr (seen.once x) count
      by_cases turn : s.position.sideToMove = c
      · cases found : returnMove (stepState s a) with
        | some d => exact offered guarded ok seen short live turn leg fresh found
        | none =>
          refine ih (.step a seen live leg act ⟨mem, ?_, trivial⟩) (by omega) (by omega)
          intro _ d legal earlier
          exact List.find?_eq_none.mp found d ((mem_fastLegalMoves_iff _ _).mpr legal)
            (returns_iff.mpr earlier)
      · exact ih (.step a seen live leg act ⟨mem, fun h => (turn h).elim, trivial⟩)
          (by omega) (by omega)
    rw [size] at here
    have next := here.2 live
    split at next <;> rename_i turn
    · exact .oppTurn live (by simp [turn]) (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
        (fun a valid => go a valid (fun bad => by simp [turn] at bad))
    obtain ⟨a, act, leg, _⟩ := next
    have pick := avoid_agrees (n := n) i s short seen (opponent turn)
    exact .ownMove live (opponent turn) (pick.trans act) leg (go a leg (fun _ => act))

theorem Reduced.defend (ok : Reduced c g n) (guarded : Guards c g n initialState) :
    ForcesAtLeastDraw c.opponent (avoid c g n) initialState :=
  ok.play guarded .start (Nat.zero_le _)

/-- The filtered leaves give an exact test for preserving all
    earlier decisions along the retained lines. -/
theorem reduced_iff (guarded : Guards c g n initialState) :
    Reduced c g n ↔ ∃ f, ForcesAtLeastDraw c.opponent f initialState ∧ Agrees c g f n :=
  ⟨fun ok => ⟨_, ok.defend guarded, avoid_agrees⟩,
    fun ⟨_, safe, agree⟩ => agree.necessary safe⟩

end SolveChess.Horizon
