import SolveChess.Horizon.Guard
import SolveChess.FrozenPlay

/-! # Independent continuation tests for a bounded player

Different endpoints may need different histories for the repetition
test. Recompute the reference move at each turn. A successful defense
at the current state guarantees that this choice leaves some defense
at the next state. The game measure makes repeated changes legitimate.
-/

namespace SolveChess.Horizon

open OpeningCertificate

variable {c : Color} {g : Strategy c.opponent} {s : GameState} {n : Nat}

theorem cannot_win (h : ForcesAtLeastDraw c.opponent g s) : Frozen.test s c ≠ true := by
  intro yes
  have win := Frozen.attack_wins yes
  cases c with
  | white =>
    obtain ⟨_, _, w, d⟩ := guarantees_vs_guarantees win h
    rcases d with d | d <;> cases w <;> contradiction
  | black =>
    obtain ⟨_, _, d, w⟩ := guarantees_vs_guarantees h win
    rcases d with d | d <;> cases w <;> contradiction

/-- The same player works at every defensible state, even with
    different sets of claimable destinations. Evaluation can be large. -/
def restart (c : Color) : Strategy c.opponent := fun t =>
  Frozen.defend (Frozen.freeze t) c (Frozen.claimLimit t) t

theorem restart_safe {s : GameState} (no : Frozen.test s c ≠ true) :
    ForcesAtLeastDraw c.opponent (restart c) s := by
  cases Frozen.refute_win no with
  | terminal outcome ok => exact .terminal outcome ok
  | ownDrawNow live turn act claim ok => exact .ownDrawNow live turn act claim ok
  | ownDrawWithMove live turn act leg claim ok =>
    exact .ownDrawWithMove live turn act leg claim ok
  | ownMove live turn act leg next =>
    exact .ownMove live turn act leg (restart_safe (cannot_win next))
  | oppTurn live turn now after all =>
    exact .oppTurn live turn now after fun m leg => restart_safe (cannot_win (all m leg))
termination_by stateMeasure s
decreasing_by all_goals exact stateMeasure_lt_of_ongoing live leg

/-- The tail is free to change at a fixed ply, including on the very
    first turn after the prefix. -/
def switchAt (s : GameState) (n : Nat) (g tail : Strategy c.opponent) :
    Strategy c.opponent := fun t =>
  if t.history.length < s.history.length + n then g t else tail t

def Defensible (c : Color) (g : Strategy c.opponent) (n : Nat) (s : GameState) : Prop :=
  ∀ ms : List Move, ms.length = n → LegalLine s ms → Permits c.opponent g s ms →
    Ongoing (ms.foldl stepState s) → Frozen.test (ms.foldl stepState s) c ≠ true

theorem prefix_agrees {d : Color} {f h : Strategy d} {ms : List Move}
    (same : ∀ t : GameState, s.history.length ≤ t.history.length →
      t.history.length < s.history.length + ms.length → f t = h t)
    (permitted : Permits d f s ms) : Permits d h s ms := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih =>
    rw [List.length_cons] at same
    refine ⟨fun turn => (same s (by omega) (by omega)).symm.trans (permitted.1 turn),
      ih ?_ permitted.2⟩
    intro t lo hi
    simp only [stepState, List.length_cons] at lo hi
    exact same t (by omega) (by omega)

theorem Guards.replace {f : Strategy c.opponent} (guarded : Guards c g n s)
    (same : ∀ t : GameState, s.history.length ≤ t.history.length →
      t.history.length < s.history.length + n → g t = f t) : Guards c f n s := by
  induction n generalizing s with
  | zero => exact guarded
  | succ n ih =>
    refine ⟨guarded.safe, fun live => ?_⟩
    have next := guarded.2 live
    have more (m : Move) (rest : Guards c g n (stepState s m)) :
        Guards c f n (stepState s m) := by
      apply ih rest
      intro t lo hi
      simp only [stepState, List.length_cons] at lo hi
      exact same t (by omega) (by omega)
    split at next <;> rename_i turn
    · rw [if_pos turn]
      exact fun m leg => more m (next m leg)
    rw [if_neg turn]
    obtain ⟨m, move, leg, rest⟩ := next
    exact ⟨m, (same s (by omega) (by omega)).symm.trans move, leg, more m rest⟩

theorem history_length (s : GameState) (ms : List Move) :
    (ms.foldl stepState s).history.length = s.history.length + ms.length := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [stepState, List.length_cons]
    omega

theorem Defensible.safe (ok : Defensible c g n s) (guarded : Guards c g n s) :
    ForcesAtLeastDraw c.opponent (switchAt s n g (restart c)) s := by
  have same : ∀ t : GameState, s.history.length ≤ t.history.length →
      t.history.length < s.history.length + n → g t = switchAt s n g (restart c) t := by
    intro t _ lt
    simp [switchAt, lt]
  apply (guarded.replace same).finish
  intro ms len line played live
  have allowed : Permits c.opponent g s ms := prefix_agrees (by
    rw [len]
    exact fun t lo hi => (same t lo hi).symm) played
  apply keepLaterActions (restart_safe (ok ms len line allowed live))
  intro t late
  rw [history_length, len] at late
  simp [switchAt, Nat.not_lt.mpr late]

theorem extend_iff (guarded : Guards c g n s) :
    (∃ tail, ForcesAtLeastDraw c.opponent (switchAt s n g tail) s) ↔ Defensible c g n s := by
  refine ⟨?_, fun ok => ⟨_, ok.safe guarded⟩⟩
  rintro ⟨tail, safe⟩ ms len line allowed _
  refine cannot_win (restrict safe line ?_)
  apply prefix_agrees _ allowed
  intro t _ lt
  rw [len] at lt
  simp [switchAt, lt]

end SolveChess.Horizon
