import SolveChess.Contact.Window
import SolveChess.Reflect.InterceptPlay
import SolveChess.Reflect.Converge

/-! # One escape after a clock reset

The player commits to the reset. If every alternative to the escape
loses immediately, the exact question for that move is whether the
player can defend the escape. The equivalence includes other live
arrivals, where a player might instead be able to claim a draw.
-/

namespace SolveChess.Reflect.Split.Develop.Converge

open Bounds Frozen Horizon OpeningCertificate Finish.Guard Intercept

variable {c : Color} {s t : GameState} {m : Move} {r : Route} {p : Position} {k : Nat}

/-- Requiring a move rules out a claim at entry. -/
theorem commit (turn : s.position.sideToMove = c.opponent)
    (ok : IsLegalAction s (.move m)) : Uses c s m ↔ Safe c (stepState s m) := by
  constructor
  · rintro ⟨g, picked, hold⟩
    exact ⟨_, restrict hold (ms := [m]) ⟨ok, trivial⟩ ⟨fun _ => picked, trivial⟩⟩
  rintro ⟨g, hold⟩
  have first : lead s m g s = .move m := if_pos rfl
  refine ⟨_, first, .ownMove ok.1 turn first ok.2 (keepLaterActions hold ?_)⟩
  intro z later
  simp only [stepState, List.length_cons] at later
  exact (if_neg (by omega : z.history.length ≠ s.history.length)).symm

/-- A clock reset removes earlier history from this commitment, even if
    the old and new arrivals have different halfmove clocks. -/
theorem commit_reset (old : ReachableState s) (live : Ongoing s)
    (turn : s.position.sideToMove = c.opponent) (leg : IsLegalMove s.position m)
    (reset : resetsHalfMoveClock s.position m = true)
    (reach : ReachableState t) (going : Ongoing t)
    (same : positionKey s.position = positionKey t.position) :
    Uses c t m ↔ Safe c (stepState s m) := by
  have other : t.position.sideToMove = c.opponent :=
    (congrArg PositionKey.sideToMove same).symm.trans turn
  have legal := (isLegalMove_iff_of_positionKey_eq same m).mp leg
  have board : s.position.board = t.position.board := congrArg PositionKey.board same
  have zero : resetsHalfMoveClock t.position m = true := by
    simpa only [Frozen.reset_eq, isPawnMove, board] using reset
  rw [commit other ⟨going,legal⟩, safe_iff, safe_iff, Contact.reset_test reach going legal zero,
      Contact.reset_test old live leg reset, applyMove_eq_of_positionKey_eq same m]

def Route.reset (c : Color) (r : Route) : Bool :=
  r.before.position.sideToMove == c.opponent &&
    resetsHalfMoveClock r.before.position r.checkMove

/-- The exact residual condition when we insist on the indicated move. -/
def Exact (c : Color) (r : Route) (P : Prop) : Prop :=
  ∀ t, ReachableState t → Ongoing t → positionKey r.before.position = positionKey t.position →
    (Uses c t r.checkMove ↔ P)

theorem Result.exact_reset (ok : Result c p k r) (zero : r.reset c = true) :
    Exact c r (Safe c r.last) := by
  simp only [Route.reset, Bool.and_eq_true, beq_iff_eq] at zero
  intro u reach live eq
  rw [commit_reset ok.source ok.played.1 zero.1 ok.played.2 zero.2 reach live eq]
  change Safe c r.choice ↔ Safe c r.last
  rw [safe_iff, safe_iff]
  apply not_congr
  rw [Frozen.test_iff, Frozen.test_iff]
  cases c
  · exact ok.exactValue .whiteWins
  · exact ok.exactValue .blackWins

def testReset (r : Line) : Bool :=
  pair r.direct.last.position r.direct.last.halfMoveClock r &&
    r.direct.reset .white && r.other.reset .black &&
    r.direct.last.halfMoveClock == r.other.last.halfMoveClock

def Line.escape (r : Line) := Safe .white r.direct.last ∨ Safe .black r.other.last

/-- A single answer in either order suffices on every ongoing arrival in
    both orders. Necessity concerns a player who makes the chosen move. -/
theorem one_escape {x : Line} (pass : testReset x = true) :
    Exact .white x.direct x.escape ∧ Exact .black x.other x.escape := by
  simp only [testReset, Bool.and_eq_true, beq_iff_eq] at pass
  obtain ⟨⟨⟨checked, direct⟩, other⟩, eq⟩ := pass
  obtain ⟨a,b,_⟩ := shared checked
  have agree : Safe .white x.direct.last ↔ Safe .black x.other.last := by
    rw [safe_iff, safe_iff]
    apply not_congr
    have left : Frozen.test x.direct.choice .white = true ↔ Frozen.test x.direct.last .white = true := by
      rw [Frozen.test_iff, Frozen.test_iff]
      exact a.exactValue .whiteWins
    have right : Frozen.test x.other.choice .black = true ↔ Frozen.test x.other.last .black = true := by
      rw [Frozen.test_iff, Frozen.test_iff]
      exact b.exactValue .blackWins
    rw [← left, ← right, a.atClock, b.atClock, eq]
    exact (wins_iff (c := .white)).symm
  constructor
  · intro t reach live key
    rw [a.exact_reset direct t reach live key, Line.escape, ← agree, or_self]
  · intro t reach live key
    rw [b.exact_reset other t reach live key, Line.escape, agree, or_self]

end SolveChess.Reflect.Split.Develop.Converge
