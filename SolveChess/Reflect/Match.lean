import SolveChess.Reflect.Split
import SolveChess.Horizon.Continuation

/-! # Exact game values after the two move orders

The reflected position may have a different raw en passant field,
and the lengths of the histories differ. Both histories have only
single occurrences and both clocks are zero. -/

namespace SolveChess.Reflect.Split

open Bounds Frozen OpeningCertificate Horizon

def before (f : Fin 8) (m : Move) := [m, jump f]
def after (f : Fin 8) (m : Move) := [one f, move m, two f]
def endOf (ms : List Move) := ms.foldl stepState initialState

def ready (ms : List Move) : Bool :=
  prefixOK initialState ms && once (endOf ms) && (endOf ms).halfMoveClock == 0

set_option maxRecDepth 24000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem all_ready (f : Fin 8) (m : Move) (leg : IsLegalMove initialPosition m) :
    ready (before f m) = true ∧ ready (after f m) = true := by
  have all : ∀ i : Fin 8, (fastLegalMoves initialPosition).all
      (fun x => ready (before i x) && ready (after i x)) = true := by decide +kernel
  exact (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp (all f) m ((mem_fastLegalMoves_iff _ _).mpr leg))

variable {ms : List Move} {m : Move} {c : Color} {f : Fin 8}

theorem once_test {s : GameState} (ok : once s = true) (a : Color) :
    Frozen.test s a = wins noKeys a s.position s.halfMoveClock := by
  have few (x : PositionKey) : s.history.count x < 2 := by
    by_cases mem : x ∈ s.history
    · have lt := List.all_eq_true.mp ok x mem
      have eq : sameKey x = fun other => other == x := by
        funext other
        apply Bool.eq_iff_iff.mpr
        rw [sameKey_iff, beq_iff_eq, eq_comm]
      simp only [eq, decide_eq_true_eq] at lt
      simpa [List.count, List.countP_eq_length_filter] using lt
    simp [List.count_eq_zero_of_not_mem mem]
  have empty : freeze s = noKeys := by
    funext x
    simp [freeze, noKeys, Nat.not_le.mpr (few x)]
  have small : repetitionCount s < 2 := few _
  rw [Frozen.test, if_pos ⟨by omega, .inr (by omega)⟩, empty]

theorem fresh_test (ok : ready ms = true) (a : Color) :
    Frozen.test (endOf ms) a = wins noKeys a (endOf ms).position 0 := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
  rw [once_test ok.1.2, ok.2]

theorem follow (ok : ready ms = true) (win : wins noKeys c (endOf ms).position 0 = true) :
    LegalLine initialState ms ∧ ∃ g, ForcesWin c g (endOf ms) := by
  have yes := Frozen.test_iff.mp ((fresh_test ok c).trans win)
  simp only [ready, Bool.and_eq_true] at ok
  exact ⟨legal_to_live ok.1.1 ok.1.2 (not_dead win), yes⟩

theorem same_game (i : Fin 8) (leg : IsLegalMove initialPosition m) (a : Color) :
    Frozen.test (endOf (after i m)) a.opponent = true ↔
      Frozen.test (endOf (before i m)) a = true := by
  obtain ⟨directOK, splitOK⟩ := all_ready i _ leg
  rw [fresh_test splitOK, fresh_test directOK]
  have eq := (after_single (after_first i leg).2).2.2.2
  rw [move_move] at eq
  change wins noKeys a.opponent (delayed i (move m)) 0 = true ↔
    wins noKeys a (direct i m) 0 = true
  rw [← wins_congr eq]
  simpa only [Color.opponent_opponent] using
    (wins_iff (p := delayed i (move m)) (c := a.opponent) (k := 0)).symm

end SolveChess.Reflect.Split
