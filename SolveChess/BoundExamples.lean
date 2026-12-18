import SolveChess.BoundTable

/-! # Two certificates for one queen ending

White's king is on c6 and queen on h2, Black's king is on a7, White to
move. A four-entry table proves a win through halfmove 97. A table with
the root and its 27 successors proves Black's defense from halfmove 98.
Both tables are checked against the empty fixed set, so the theorems state
their requirements on the history directly.
-/

namespace SolveChess.BoundExamples

open Bounds Frozen Square

/-- White king and queen against a lone king. -/
def ending (wk q bk : Square) (turn : Color) : Position :=
  ⟨((Board.empty.set wk (some ⟨.white, .king⟩)).set q (some ⟨.white, .queen⟩)).set
    bk (some ⟨.black, .king⟩), turn, .none, none⟩

def root : Position := ending c6 h2 a7 .white
def afterCheck : Position := ending c6 c7 a7 .black
def corner : Position := ending c6 c7 a8 .white
def edge : Position := ending c6 c7 a6 .white

/-- `Qc7+` is followed by `Qb7#` or `Qb6#`. The bound rises by one on
    each quiet move. A position with mate in one holds at every clock. -/
def winTable : Table :=
  .ofList [⟨root, 98⟩, ⟨afterCheck, 99⟩, ⟨corner, 150⟩, ⟨edge, 150⟩]

theorem winTable_ok : winTable.checkLower (fun _ => false) .white = true := by
  decide +kernel

/-- White wins through halfmove 97. The root may have occurred up to four
    times. Each position on the mating line may have occurred once. -/
theorem win {s : GameState} (here : s.position = root) (clock : s.halfMoveClock ≤ 97)
    (reps : repetitionCount s < 5)
    (seen : ∀ p ∈ [afterCheck, corner, edge], s.history.count (positionKey p) < 2) :
    ForcesWin .white (attack (fun _ => false) .white winTable.lower) s := by
  have bound : winTable.lower root = 98 := by decide +kernel
  refine Table.attack_wins winTable_ok (by rw [here, bound]; omega) reps (.inl (by rw [here]; rfl)) ?_
  intro e he ne
  have cases : e.position = root ∨ e.position ∈ [afterCheck, corner, edge] := by
    simp only [winTable, Table.ofList, List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  rcases cases with same | other
  · exact (ne (by rw [same, here])).elim
  · exact seen _ other

/-- Every White move lets Black reach halfmove 100 with a quiet king move. -/
def drawTable : Table :=
  .ofList (⟨root, 98⟩ :: (legalMoves root).map fun m => ⟨applyMove root m, 99⟩)

theorem drawTable_ok : drawTable.checkUpper (fun _ => false) .white = true := by
  decide +kernel

/-- From halfmove 98 Black holds the draw after any history. -/
theorem hold {s : GameState} (here : s.position = root) (clock : 98 ≤ s.halfMoveClock) :
    ForcesAtLeastDraw .black
      (defend (fun _ => false) .white drawTable.upper (claimLimit s)) s := by
  have bound : drawTable.upper root = 98 := by decide +kernel
  refine Table.defend_safe drawTable_ok (fun _ h => by simp at h) (by rw [here, bound]; exact clock) ?_
  rw [here]
  decide

/-- The search agrees at the boundary clocks. -/
theorem boundary : wins (fun _ => false) .white root 97 = true ∧
    wins (fun _ => false) .white root 98 = false :=
  ⟨Table.lower_wins winTable_ok (by decide +kernel),
    Table.upper_fails drawTable_ok (by decide +kernel) (by decide)⟩

/-- info: 'SolveChess.Bounds.attack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bounds.attack

/-- info: 'SolveChess.Bounds.defend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bounds.defend

/-- info: 'SolveChess.BoundExamples.winTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms winTable

#guard attack (fun _ => false) .white winTable.lower ⟨root, 97, [positionKey root]⟩ ==
  .move ⟨h2, c7, none⟩
#guard attack (fun _ => false) .white winTable.lower ⟨corner, 99, []⟩ == .move ⟨c7, b7, none⟩

end SolveChess.BoundExamples
