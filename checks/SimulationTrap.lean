import SolveChess.Replay

/-!
Regression from Neon's review. Run after building SolveChess.Replay.
A model that deletes Ka2 and calls the result stalemate would hide a forced loss.
The position is a fresh test fixture. We make no claim about opening reachability.
-/

namespace SimulationTrap

open SolveChess SolveChess.Frozen SolveChess.Replay SolveChess.Square

set_option maxHeartbeats 2000000

/-- 8/8/8/1q6/p7/P7/8/K1k5 w - - 0 1 -/
def start : Position :=
  ⟨((((Board.empty.set a1 (some ⟨.white, .king⟩)).set c1 (some ⟨.black, .king⟩)).set
    a3 (some ⟨.white, .pawn⟩)).set a4 (some ⟨.black, .pawn⟩)).set
    b5 (some ⟨.black, .queen⟩), .white, .none, none⟩

def fresh : GameState := ⟨start, 0, [positionKey start]⟩
def escape : Move := ⟨a1, a2, none⟩
def reply : Move := ⟨b5, b2, none⟩
def afterKing : Position := applyMove start escape

theorem unchecked : ¬ InCheck start.board .white := by decide +kernel

theorem unique : ∀ m, IsLegalMove start m ↔ m = escape := by
  have one : fastLegalMoves start = [escape] := by decide +kernel
  intro m
  rw [← mem_fastLegalMoves_iff, one, List.mem_singleton]

theorem mobile : HasLegalMove start := ⟨escape, (unique escape).mpr rfl⟩

theorem finish : IsLegalMove afterKing reply ∧ Mate .black (applyMove afterKing reply) :=
  ⟨(mem_fastLegalMoves_iff _ _).mp (by decide +kernel), mateB_iff.mp (by decide +kernel)⟩

/-- A transition relation with no defender moves makes the translation
    obligation vacuous but cannot supply the concrete defender's turn. -/
theorem false_stalemate (enabled : Move → Prop) (none : ∀ m, ¬ enabled m) :
    (∀ m, enabled m → IsLegalMove start m) ∧
    ¬ (HasLegalMove start → ∃ m, enabled m) := by
  refine ⟨fun m h => (none m h).elim, ?_⟩
  intro translates
  obtain ⟨m, h⟩ := translates mobile
  exact none m h

theorem win : ∃ f, ForcesWin .black f fresh := by
  have first : tick start 0 escape = 1 := by decide +kernel
  have clear : freeze fresh (positionKey afterKing) = false := by
    unfold freeze
    exact decide_eq_false (fun h => by
      have hle : fresh.history.count (positionKey afterKing) ≤ 1 := List.count_le_length
      omega)
  have next : wins (freeze fresh) .black afterKing 1 = true := by
    apply wins_spec.mpr
    refine .inr ⟨by decide, .inl rfl, ⟨reply, finish.1⟩, by decide +kernel, ?_⟩
    rw [if_pos (show afterKing.sideToMove = .black from rfl)]
    exact ⟨reply, finish.1, good_iff.mpr (.inl finish.2)⟩
  apply test_iff.mp
  have once : repetitionCount fresh ≤ 1 := List.count_le_length
  rw [test, if_pos (by exact ⟨by omega, .inr (by omega)⟩)]
  change wins (freeze fresh) .black start 0 = true
  apply wins_spec.mpr
  refine .inr ⟨by decide, .inr (by decide), mobile, by decide +kernel, ?_⟩
  rw [if_neg (show start.sideToMove ≠ .black by decide)]
  intro m legal
  rw [(unique m).mp legal, good_iff, first]
  exact .inr ⟨by decide, clear, next⟩

#print axioms win
#print axioms false_stalemate

end SimulationTrap

