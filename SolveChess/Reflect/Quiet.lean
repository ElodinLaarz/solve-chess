import SolveChess.Reflect.Combine
import SolveChess.Reflect.QuietData
import SolveChess.Reflect.Ranked

/-! # Add counterattacks with a non-checking move to the fixed opening -/

namespace SolveChess.Reflect.Split.Develop.OpeningReplay

open Horizon Bounds OpeningCertificate Finish.Ranked

def quiet : Defense := indexed _ (Finish.closed Finish.Quiet.passed)
def augmented : Defense := merge (combined shared) quiet

def library : List Finish.Case :=
  lastExit :: Finish.Alternate.plans ++ Finish.Quiet.plans ++ Finish.Guard.plans

theorem libraryOK : library.all Finish.Case.check = true := by
  simp only [library, List.all_append, List.all_cons, lastOK, Finish.Alternate.passed,
    Finish.Quiet.passed, Finish.Guard.passed, Bool.and_self]

/-- Construct the index once for all queries in a batch. -/
def index := (entries library).map fun (p,v) => (Replay.code p, v)
def rating : Lower := fun p => lookup (Replay.code p) index
def asBlack := Finish.Ranked.play .black rating
def asWhite := Finish.Ranked.play .white (rating ∘ pos)

private theorem rating_eq : rating = table library := by
  unfold rating index table score
  rfl

theorem libraryWins {x : Finish.Case} (mem : x ∈ library) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black asBlack (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white asWhite (endOf x.split) (2*x.depth)) := by
  unfold asBlack asWhite
  rw [rating_eq]
  exact Finish.Ranked.both libraryOK mem

def rate : Color → Lower
  | .black => rating
  | .white => rating ∘ pos

/-- The same players work inside the library even after transposing
    from an unrelated opening. Check only the history that can matter. -/
theorem inside {s : GameState} {c : Color} (early : s.halfMoveClock < rate c s.position)
    (few : repetitionCount s < 3)
    (fresh : ∀ q, rate c s.position < rate c q → s.history.count (positionKey q) < 2) :
    ForcesBy c (Finish.Ranked.play c (rate c)) s (100 - rate c s.position) := by
  have resp : Respects rating := by rw [rating_eq]; exact same _
  have good : Valid .black rating := by rw [rating_eq]; exact Finish.Ranked.valid libraryOK
  refine fromScore ?_ ?_ early (by omega) few fresh
  · cases c with
    | black => exact resp
    | white => exact Reflect.respects resp
  cases c with
  | black => exact good
  | white => exact Finish.Ranked.reflect good

/-- An opening strategy that can guarantee a draw must avoid every
    covered key while the clock and repetition margin still suffice. -/
theorem avoid {ms : List Move} {c : Color} {g : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent g initialState)
    (line : LegalLine initialState ms) (allows : Permits c.opponent g initialState ms)
    (few : repetitionCount (endOf ms) < 3)
    (fresh : ∀ q, rate c (endOf ms).position < rate c q →
      (endOf ms).history.count (positionKey q) < 2) :
    rate c (endOf ms).position ≤ (endOf ms).halfMoveClock := by
  apply Nat.le_of_not_gt
  intro early
  exact cannot_win (c := c) (restrict safe line allows)
    (Frozen.test_iff.mpr ⟨_, (inside early few fresh).1⟩)

theorem fewer (book : Book) {e : Entry} (mem : e ∈ scan augmented book) :
    e ∈ scan (combined shared) book :=
  (merge_sub (combined shared) quiet book mem).1

def augmentedBound : Upper :=
  preferZero bookBound (indexBound (indexKeys (Finish.collect Finish.Quiet.plans)))

theorem augmentedBound_eq : augmented.bound = augmentedBound := by
  simp only [augmentedBound, augmented, merge, bookBound_eq, quiet, indexed]

def finishAugmented (book : Book) (checked : Develop.check book = true)
    (done : scan augmented book = []) : WeakSolution :=
  solveWith augmentedBound augmented augmentedBound_eq book checked
    ((scan_eq augmented book).symm.trans done)

end SolveChess.Reflect.Split.Develop.OpeningReplay
