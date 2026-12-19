import SolveChess.Entry.Delay

/-! # What even a history-dependent defense must do

Until its first capture opportunity a defender may follow the plan,
force a capture opportunity on the next turn, or claim a draw.
After that opportunity it is completely unrestricted.
-/

namespace SolveChess.Entry

open OpeningCertificate Contact

variable {s : GameState} {ms : List Move} {c : Color} {h : Hint}
  {d a : Move} {f : Strategy c.opponent}

/-- Reach a state along a legal game that actually follows the
    defender, without passing up any earlier capture. -/
inductive Played (c : Color) (f : Strategy c.opponent) : GameState → Prop where
  | start : Played c f initialState
  | step {s : GameState} {m : Move} : Played c f s → Ongoing s → IsLegalMove s.position m →
      (s.position.sideToMove = c.opponent → ¬ HasCapture s.position ∧ f s = .move m) →
      Played c f (stepState s m)

/-- Only prescribe the move on lines that have not already reached
    a chance to capture. No restriction on which draws to claim. -/
def Restricted (c : Color) (f : Strategy c.opponent) : Prop :=
  ∀ s, Played c f s → s.history.length ≤ 14 → (∀ h, Before c h s) →
    Ongoing s → s.position.sideToMove = c.opponent → ¬ HasCapture s.position →
    ∀ m, IsLegalMove s.position m → f s = .move m →
    m = plan c s.position ∨ pressure s.position m = true

def unique (s : GameState) : Bool :=
  s.history.all fun k => decide (s.history.count k < 2)

private theorem unique_count (ok : unique s = true) (k : PositionKey) :
    s.history.count k < 2 := by
  by_cases mem : k ∈ s.history
  · exact of_decide_eq_true (List.all_eq_true.mp ok k mem)
  · simp [List.count_eq_zero_of_not_mem mem]

private theorem earlier (s : GameState) (ms : List Move) (k : PositionKey) :
    s.history.count k ≤ (ms.foldl stepState s).history.count k := by
  induction ms generalizing s with
  | nil => exact Nat.le_refl _
  | cons m rest ih =>
    apply Nat.le_trans _ (ih (stepState s m))
    simp [stepState, List.count_cons]

private theorem follow (rule : Restricted c f) (safe : ForcesAtLeastDraw c.opponent f s)
    (played : Played c f s) (len : s.history.length + ms.length ≤ 15)
    (before : ∀ g, Before c g s) (line : LegalLine s ms)
    (picks : ∀ g, follows c g s ms = true) (short : s.halfMoveClock + ms.length < 99)
    (onceOnly : unique (ms.foldl stepState s) = true) :
    ForcesAtLeastDraw c.opponent f (ms.foldl stepState s) := by
  induction ms generalizing s with
  | nil => exact safe
  | cons m rest ih =>
    have go := line.1.1
    have leg := line.1.2
    have claim (k) : s.history.count k < 2 :=
      Nat.lt_of_le_of_lt (earlier s (m :: rest) k) (unique_count onceOnly k)
    have steps (g) := (Bool.and_eq_true _ _).mp (picks g)
    have chosen (g) (side : s.position.sideToMove = c.opponent) :
        ¬ HasCapture s.position ∧ choose c g s.position = m := by
      have yes := (steps g).1
      simpa [side, ← Bool.not_eq_true, available_iff] using yes
    have next (g) := Before.step (before g) go leg (chosen g)
    simp only [List.length_cons] at len
    have bound : (stepState s m).history.length + rest.length ≤ 15 := by
      simp only [stepState, List.length_cons]
      omega
    have time : (stepState s m).halfMoveClock + rest.length < 99 := by
      simp only [List.length_cons] at short
      simp only [stepState]
      split <;> omega
    have finish (nextSafe : ForcesAtLeastDraw c.opponent f (stepState s m))
        (actual : s.position.sideToMove = c.opponent → f s = .move m) :=
      ih nextSafe (.step played go leg (fun side => ⟨(chosen (fun _ => m) side).1, actual side⟩))
        bound next line.2 (fun g => (steps g).2) time onceOnly
    cases safe with
    | terminal out => exact (go ⟨_, out⟩).elim
    | ownDrawNow _ _ _ now =>
      have reps : repetitionCount s < 2 := claim _
      unfold CanClaimDrawNow at now
      omega
    | @ownDrawWithMove _ d _ _ _ _ after =>
      have reps : repetitionCount (stepState s d) < 3 := by
        have few := claim (positionKey (applyMove s.position d))
        simp only [repetitionCount, stepState, List.count_cons_self]
        omega
      have clock : (stepState s d).halfMoveClock < 100 := by
        simp only [stepState]
        split <;> omega
      exact (after.elim (Nat.not_le_of_gt reps) (Nat.not_le_of_gt clock)).elim
    | @ownMove _ d _ turn move legal tail =>
      have no := (chosen (fun _ => d) turn).1
      have actual := (chosen (fun _ => d) turn).2
      have same : d = m := by
        rcases rule s played (by omega) before go turn no d legal move with fixed | press
        · simp [choose, fixed] at actual
          exact fixed.trans actual
        · simpa [choose, press] using actual
      subst d
      exact finish tail (fun _ => move)
    | oppTurn _ turn _ _ all =>
      exact finish (all m leg) (fun side => (Color.opponent_ne_self c.opponent
        (turn.symm.trans side)).elim)

theorem Failed.no_defense (bad : Failed c h (ms.foldl stepState initialState) d a)
    (path : prefixOK initialState ms = true) (onceOnly : once (ms.foldl stepState initialState) = true)
    (fresh : unique (ms.foldl stepState initialState) = true) (short : ms.length ≤ 14)
    (picks : ∀ g, follows c g initialState ms = true) (rule : Restricted c f) :
    ¬ ForcesAtLeastDraw c.opponent f initialState := by
  intro safe
  have line := legal_to_live path onceOnly bad.offer.live.not_deadPosition
  have last := follow rule safe .start (by simp [initialState]; omega) (fun _ => .start)
    line picks (by simp [initialState]; omega) fresh
  have loss : ForcesAtLeastDraw c.opponent f (stepState (ms.foldl stepState initialState) d) := by
    cases last with
    | terminal out => exact (bad.offer.live ⟨_, out⟩).elim
    | ownDrawNow _ _ _ now => exact (bad.offer.now now).elim
    | ownDrawWithMove _ _ _ leg later => exact (bad.offer.after _ leg later).elim
    | ownMove _ _ _ leg post => exact bad.only _ leg ▸ post
    | oppTurn _ turn => simp [bad.offer.side] at turn
  cases c with
  | white =>
    obtain ⟨_, _, win, save⟩ := guarantees_vs_guarantees bad.win loss
    rcases save with save | save <;> cases win <;> contradiction
  | black =>
    obtain ⟨_, _, save, win⟩ := guarantees_vs_guarantees loss bad.win
    rcases save with save | save <;> cases win <;> contradiction

end SolveChess.Entry
