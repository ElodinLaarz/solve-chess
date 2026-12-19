import SolveChess.Forward

/-! A winning branch discovered by forward search, replayed in the kernel. -/

namespace SolveChess.ForwardExamples

open Square Forward OpeningCertificate

/-- After 1.e4 f6 2.d4 h6 the forced continuation is
    3.Qh5+ g6 4.Qxg6#. All 32 pieces are present at the start of the search. -/
def moves : List Move := [⟨e2, e4, none⟩, ⟨f7, f6, none⟩, ⟨d2, d4, none⟩, ⟨h7, h6, none⟩]

def target : GameState := moves.foldl stepState initialState

def whiteWin : List Row :=
  [⟨[], 1⟩,
   ⟨[⟨d1, h5, none⟩], 2⟩,
   ⟨[⟨d1, h5, none⟩, ⟨g7, g6, none⟩], 1⟩]

def certificate : OpeningCertificate := .win .white (table target.position whiteWin)

set_option Elab.async false in
theorem accepted : certificate.check target = true := by checkAttack whiteWin

theorem reachable : ReachableState target :=
  .replay .initial (legal (ms := moves) (by decide +kernel) accepted)

def solution : SolutionFrom target := certificate.solveAt target accepted

theorem whiteWins : HasValue target .whiteWins :=
  solution.hasValue

/-- A Black strategy that answers 1.e4 with ...f6 must choose something
    other than ...h6 against 2.d4 if it guarantees at least a draw. -/
theorem black_must_deviate {b : Strategy .black} (safe : ForcesAtLeastDraw .black b initialState)
    (reply : b (stepState initialState ⟨e2, e4, none⟩) = .move ⟨f7, f6, none⟩) :
    b ([⟨e2, e4, none⟩, ⟨f7, f6, none⟩, ⟨d2, d4, none⟩].foldl stepState initialState)
      ≠ .move ⟨h7, h6, none⟩ := by
  intro second
  apply refutes (ms := moves) (by decide +kernel) accepted safe
  exact ⟨(fun wrong => by cases wrong), fun _ => reply, (fun wrong => by cases wrong),
    fun _ => second, trivial⟩

end SolveChess.ForwardExamples

/-- info: 'SolveChess.ForwardExamples.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.ForwardExamples.solution
/-- info: 'SolveChess.ForwardExamples.whiteWins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.ForwardExamples.whiteWins
/-- info: 'SolveChess.ForwardExamples.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.ForwardExamples.reachable
