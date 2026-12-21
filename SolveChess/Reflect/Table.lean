import SolveChess.Reflect.Split
import SolveChess.Horizon.Replies

/-! # Checking a single table of replies for both defenses -/

namespace SolveChess.Reflect.Split

open Bounds Horizon Frozen

/-- The first pair of moves needs no table row of its own. The clock
    must be zero at every position immediately after the double push. -/
def roots (f : Fin 8) (home : Table) : Bool :=
  (fastLegalMoves initialPosition).all fun m => Replies.listed home (direct f m) 0

theorem roots_covered {f : Fin 8} {home : Table} (hi : Upper) (start : roots f home = true) :
    Covered f (Replies.extend .white home hi) := by
  intro m leg
  obtain ⟨n, found, le⟩ := Replies.listed_iff.mp
    (List.all_eq_true.mp start m ((mem_fastLegalMoves_iff _ _).mpr leg))
  have turn : (direct f m).sideToMove = .white := rfl
  simp [Replies.extend, turn, Table.upperWith, Table.upper, found, Nat.eq_zero_of_le_zero le]

/-- Only White's attacks need rows or exit bounds. The same certificate
    supplies a policy for the reflected game after White's second turn. -/
def finish_table {f : Fin 8} {home exits : Table} {hi : Upper}
    (start : roots f home = true) (checked : Replies.check .white home exits = true)
    (r : Respects hi) (ok : ∀ p, UpperOK noKeys .white hi p)
    (done : answers hi exits = true) : WeakSolution :=
  finish (Replies.respects _ _ r) (Replies.valid r ok checked done) (roots_covered hi start)

/-- If either side wins chess, a checked table on *any* file
    must include a win for White at an exit's requested clock.
    Extra exits can be unreachable. The converse need not hold. -/
theorem decisive_exit {f : Fin 8} {home exits : Table}
    (start : roots f home = true) (checked : Replies.check .white home exits = true)
    (out : ¬ HasValue initialState .draw) :
    ∃ e ∈ exits.entries, e.bound < 150 ∧ wins noKeys .white e.position e.bound = true := by
  apply Classical.byContradiction
  intro none
  have done : answers (cutoff .white) exits = true := by
    apply List.all_eq_true.mpr
    intro e mem
    apply decide_eq_true
    apply Nat.le_of_not_gt
    intro lt
    have small := Nat.lt_of_lt_of_le lt (cutoff_le _ _)
    exact none ⟨e, Array.mem_toList_iff.mp mem, small, (cutoff_iff small).mpr lt⟩
  exact out (finish_table start checked (cutoff_congr _) (valid_cutoff _) done).hasValue

end SolveChess.Reflect.Split
