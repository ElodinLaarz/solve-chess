import SolveChess.Horizon.Join
import SolveChess.Horizon.Opening

/-! # Neither player can force checkmate by their third move

The defenses need only work for the stated number of plies. Indeed,
continuing either policy blindly allows mate on the next attacker turn.
-/

namespace SolveChess.Horizon

open Square OpeningCertificate Frozen

theorem blackDefense : Holds .white shuttle 5 initialPosition := sound againstWhite
theorem whiteDefense : Holds .black shuttle 6 initialPosition := sound againstBlack

/-- A forced win by White would require at least seven plies in the worst case. -/
theorem white_minimum {f : Strategy .white} {n : Nat}
    (win : ForcesBy .white f initialState n) : 7 ≤ n := by
  apply Nat.le_of_not_lt
  intro short
  exact blackDefense.excludes_next (s := initialState) (f := f) (k := n) rfl (by omega) win

/-- A forced win by Black would require at least eight plies in the worst case. -/
theorem black_minimum {f : Strategy .black} {n : Nat}
    (win : ForcesBy .black f initialState n) : 8 ≤ n := by
  apply Nat.le_of_not_lt
  intro short
  exact whiteDefense.excludes_next (s := initialState) (f := f) (k := n) rfl (by omega) win

/-- These explicit hypotheses remain open. The global bound strategies
    can differ from the knight policy at the very first uncovered turn. -/
def finish (base : Forward.Defenses)
    (w : AtCut .white shuttle 5 initialState
      (fun s => base.bound .white s.position ≤ s.halfMoveClock))
    (b : AtCut .black shuttle 6 initialState
      (fun s => base.bound .black s.position ≤ s.halfMoveClock)) : WeakSolution :=
  draw base blackDefense whiteDefense w b

def whiteMate : List Move :=
  [⟨e2, e4, none⟩, ⟨g8, f6, none⟩, ⟨f1, c4, none⟩, ⟨f6, g8, none⟩,
   ⟨d1, h5, none⟩, ⟨g8, f6, none⟩, ⟨h5, f7, none⟩]

def blackMate : List Move :=
  [⟨g1, f3, none⟩, ⟨e7, e5, none⟩, ⟨f3, g1, none⟩, ⟨f8, c5, none⟩,
   ⟨g1, f3, none⟩, ⟨d8, h4, none⟩, ⟨f3, g1, none⟩, ⟨h4, f2, none⟩]

private def follows (c : Color) (f : Strategy c) : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms =>
    (s.position.sideToMove != c || f s == .move m) && follows c f (stepState s m) ms

private theorem permits {c : Color} {f : Strategy c} {s : GameState} {ms : List Move}
    (h : follows c f s ms = true) : Permits c f s ms := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih =>
    simp only [follows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    exact ⟨fun side => h.1.resolve_left (fun ne => ne side), ih h.2⟩

private theorem loses {c : Color} {ms : List Move}
    (path : prefixOK initialState ms = true)
    (onceOnly : once (ms.foldl stepState initialState) = true)
    (mate : Mate c (ms.foldl stepState initialState).position)
    (plays : follows c.opponent (policy c shuttle) initialState ms = true) :
    ¬ ForcesAtLeastDraw c.opponent (policy c shuttle) initialState := by
  intro safe
  have legal := legal_to_live path onceOnly (fun dead => not_checkmate_of_deadPosition dead mate.1)
  have reached := restrict safe legal (permits plays)
  have out : AutomaticOutcome (ms.foldl stepState initialState) (winnerOf c) := by
    rw [← mate.2]
    exact .checkmate mate.1
  cases reached with
  | terminal done good =>
    have eq := done.unique out
    rcases good with alt | alt
    · exact winnerOf_ne_opponent c (eq.symm.trans alt)
    · exact winnerOf_ne_draw c (eq.symm.trans alt)
  | _ => exact (show Ongoing (ms.foldl stepState initialState) by assumption) ⟨_, out⟩

set_option Elab.async false

theorem black_must_change :
    ¬ ForcesAtLeastDraw .black (policy .white shuttle) initialState :=
  loses (c := .white) (ms := whiteMate) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem white_must_change :
    ¬ ForcesAtLeastDraw .white (policy .black shuttle) initialState :=
  loses (c := .black) (ms := blackMate) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- info: 'SolveChess.Horizon.policy' does not depend on any axioms -/
#guard_msgs in #print axioms policy

/-- info: 'SolveChess.Horizon.white_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_minimum

/-- info: 'SolveChess.Horizon.black_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black_minimum

/-- info: 'SolveChess.Horizon.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish

/-- info: 'SolveChess.Horizon.white_must_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms white_must_change

/-- info: 'SolveChess.Horizon.black_must_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms black_must_change

end SolveChess.Horizon
