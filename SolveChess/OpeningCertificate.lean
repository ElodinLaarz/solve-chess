import SolveChess.Exact

/-! # From a finite search result to playable chess

A search can submit one lower bound table or two upper bound tables.
The checker takes the target state from the caller. It checks the whole
certificate and whether the bounds cover the target at its actual clock.
The budget, move ordering and score of the search have no role in the proof.
-/

namespace SolveChess

open Bounds Frozen

inductive OpeningCertificate where
  | win (attacker : Color) (lower : Table)
  | draw (againstWhite againstBlack : Table)

namespace OpeningCertificate

def outcome : OpeningCertificate → Outcome
  | .win .white _ => .whiteWins
  | .win .black _ => .blackWins
  | .draw .. => .draw

/-- A winning line may use the empty frozen set only with a suitable history.
    Compare keys with the same equality test as the table index. -/
def once (s : GameState) : Bool :=
  s.history.all fun key => (s.history.filter (sameKey key)).length < 2

private theorem count_lt {s : GameState} (h : once s = true) (key : PositionKey) :
    s.history.count key < 2 := by
  by_cases mem : key ∈ s.history
  · have lt := List.all_eq_true.mp h key mem
    have eq : sameKey key = fun other => other == key := by
      funext other
      apply Bool.eq_iff_iff.mpr
      rw [sameKey_iff, beq_iff_eq, eq_comm]
    simp only [eq, decide_eq_true_eq] at lt
    simpa [List.count, List.countP_eq_length_filter] using lt
  · simp [List.count_eq_zero_of_not_mem mem]

def check (s : GameState) : OpeningCertificate → Bool
  | .win c t =>
    decide (s.halfMoveClock < t.lower s.position) && once s && t.checkLower noKeys c
  | .draw w b =>
    decide (w.upper s.position ≤ s.halfMoveClock) &&
    decide (b.upper s.position ≤ s.halfMoveClock) &&
    decide (¬ IsCheckmate s.position) &&
    w.checkUpper noKeys .white && b.checkUpper noKeys .black

private theorem force {s : GameState} {c : Color} {t : Table}
    (ok : check s (.win c t) = true) :
    ForcesWin c (attack noKeys c t.lower) s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have reps : repetitionCount s < 2 := count_lt ok.1.2 _
  exact Table.attack_wins ok.2 ok.1.1 (by omega) (.inr (by omega))
    (fun e _ _ => count_lt ok.1.2 (positionKey e.position))

/-- The strategies use just the submitted tables and the current game state. -/
def solveAt (s : GameState) (a : OpeningCertificate) (ok : a.check s = true) :
    SolutionFrom s :=
  match a with
  | .win .white t => .whiteWins (attack noKeys .white t.lower) (force ok)
  | .win .black t => .blackWins (attack noKeys .black t.lower) (force ok)
  | .draw w b => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have nm := ok.1.1.2
    exact Bounds.draw (white := w.upper) (black := b.upper)
      (Table.upper_ok ok.1.2) (Table.upper_ok ok.2) ok.1.1.1.1 ok.1.1.1.2
      (fun h => nm h.1) (fun h => nm h.1)

theorem solveAt_outcome (s : GameState) (a : OpeningCertificate) (ok : a.check s = true) :
    (a.solveAt s ok).outcome = a.outcome := by
  cases a with
  | win c _ => cases c <;> rfl
  | draw => rfl

def solve (a : OpeningCertificate) (ok : a.check initialState = true) : WeakSolution :=
  a.solveAt initialState ok

theorem value (a : OpeningCertificate) (ok : a.check initialState = true) :
    HasValue initialState a.outcome := by
  rw [← solveAt_outcome initialState a ok]
  exact (a.solve ok).hasValue

/-- Verify an opening prefix without solving dead-position reachability
    at each ply. A win at the end supplies the missing witness of life. -/
def prefixOK : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms => decide (s.halfMoveClock < 150) && decide (IsLegalMove s.position m) &&
      prefixOK (stepState s m) ms

private theorem back {s : GameState} {ms : List Move} (ok : prefixOK s ms = true)
    (unique : ∀ x, (ms.foldl stepState s).history.count x < 2)
    (live : ¬ IsDeadPosition (ms.foldl stepState s).position) :
    LegalLine s ms ∧ ¬ IsDeadPosition s.position ∧ ∀ x, s.history.count x < 2 := by
  induction ms generalizing s with
  | nil => exact ⟨trivial, live, unique⟩
  | cons m ms ih =>
    simp only [prefixOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨line, alive, counts⟩ := ih ok.2 unique live
    have prev (x) : s.history.count x < 2 := by
      have h := counts x
      simp only [stepState, List.count_cons] at h
      omega
    have reps : repetitionCount s < 2 := prev _
    have ongoing := Ongoing.of_legalMove (s := s) (m := m) ok.1.2 alive (by omega) ok.1.1
    exact ⟨⟨⟨ongoing, ok.1.2⟩, line⟩, ongoing.not_deadPosition, prev⟩

theorem legal {ms : List Move} {c : Color} {t : Table}
    (path : prefixOK initialState ms = true)
    (ok : check (ms.foldl stepState initialState) (.win c t) = true) :
    LegalLine initialState ms := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact (back path (count_lt ok.1.2) (not_dead (Table.lower_wins ok.2 ok.1.1))).1

/-- A proposed strategy permits a line when the moves on its own turns
    are exactly the moves the strategy prescribes. -/
def Permits (c : Color) (f : Strategy c) : GameState → List Move → Prop
  | _, [] => True
  | s, m :: ms => (s.position.sideToMove = c → f s = .move m) ∧
      Permits c f (stepState s m) ms

theorem restrict {c : Color} {f : Strategy c} {s : GameState} {ms : List Move}
    {P : Outcome → Prop} (g : Guarantees c f P s) (line : LegalLine s ms)
    (allowed : Permits c f s ms) : Guarantees c f P (ms.foldl stepState s) := by
  induction ms generalizing s with
  | nil => exact g
  | cons m ms ih =>
    obtain ⟨⟨live, leg⟩, rest⟩ := line
    obtain ⟨chose, tail⟩ := allowed
    refine ih ?_ rest tail
    cases g with
    | terminal h _ => exact (live ⟨_, h⟩).elim
    | ownDrawNow _ turn act _ _ => simp [chose turn] at act
    | ownDrawWithMove _ turn act _ _ _ => simp [chose turn] at act
    | ownMove _ turn act _ next =>
      cases Action.move.inj (act.symm.trans (chose turn))
      exact next
    | oppTurn _ _ _ _ all => exact all m leg

/-- Turn an extracted attack into an unconditional constraint on every
    non-losing strategy for the other side from the actual opening. -/
theorem refutes {ms : List Move} {c : Color} {t : Table}
    (path : prefixOK initialState ms = true)
    (ok : check (ms.foldl stepState initialState) (.win c t) = true)
    {f : Strategy c.opponent} (safe : ForcesAtLeastDraw c.opponent f initialState) :
    ¬ Permits c.opponent f initialState ms := by
  intro allowed
  have defense := restrict safe (legal path ok) allowed
  have win := force ok
  cases c with
  | white =>
    obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees win defense
    rcases b with eq | eq <;> cases w.symm.trans eq
  | black =>
    obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees defense win
    rcases w with eq | eq <;> cases b.symm.trans eq

end OpeningCertificate

end SolveChess
