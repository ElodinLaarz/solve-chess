import SolveChess.Contact.Fresh
import SolveChess.FrozenPlay

/-! # Exact continuation criterion for the opening policy

The set of exit positions depends on the preferences. For a given
choice, testing each such position with an empty repetition set and
clock zero is necessary and sufficient. No bound on the number of
moves preceding the change of policy is needed.
-/

namespace SolveChess.Contact

open Bounds OpeningCertificate

variable {s t : GameState} {m : Move} {c : Color} {hint : Hint}
  {tail : Strategy c.opponent}

/-- Keep the history from the first exit onward. -/
def sinceExit (c : Color) : List PositionKey → List PositionKey
  | [] => []
  | k :: ks => if (k :: ks).all (accepts c) then [] else k :: sinceExit c ks

def trim (c : Color) (s : GameState) : GameState :=
  { s with history := sinceExit c s.history }

theorem Exit.trimmed (exit : Exit c hint t) : trim c t = freshState t.position := by
  obtain ⟨s, m, inside, move, cap, rfl⟩ := exit.capture
  have empty : sinceExit c s.history = [] := by
    have on := inside.history
    cases eq : s.history with
    | nil => rfl
    | cons k ks =>
      rw [eq] at on
      rw [sinceExit, if_pos on]
  have off := exit.latched
  change (positionKey (applyMove s.position m) :: s.history).all (accepts c) = false at off
  unfold trim freshState
  simp only [stepState, resetsHalfMoveClock, cap, Bool.or_true, if_true]
  rw [sinceExit, if_neg (by simp [off]), empty]

theorem Exit.extend {d : Color} {f : Strategy d} {P : Outcome → Prop}
    (exit : Exit c hint t) (g : Guarantees d f P (freshState t.position)) :
    Guarantees d (fun u => f (trim c u)) P t := by
  apply exit.same.symm.translate (trim c) (fun u => u.history.all (accepts c) = false)
    _ exit.trimmed exit.latched g
  intro u a off
  refine ⟨by simp [stepState, off], ?_⟩
  simp only [trim, stepState]
  rw [sinceExit]
  simp [off]

/-- Any common strategy on the fresh states can handle the actual
    histories. No special structure is required of this strategy. -/
theorem join_fresh
    (ok : ∀ t, Exit c hint t → ForcesAtLeastDraw c.opponent tail (freshState t.position)) :
    ForcesAtLeastDraw c.opponent (play c hint (fun u => tail (trim c u))) initialState :=
  join (fun t exit => exit.extend (ok t exit)) .start

private theorem onward (inside : Inside c hint s) (move : Follows c hint s m)
    (safe : ForcesAtLeastDraw c.opponent (play c hint tail) s) :
    ForcesAtLeastDraw c.opponent (play c hint tail) (stepState s m) :=
  restrict (ms := [m]) safe ⟨⟨move.live, move.legal⟩, trivial⟩
    ⟨fun side => by simp [play, inside.history, move.choice side], trivial⟩

theorem Inside.retains (inside : Inside c hint s)
    (safe : ForcesAtLeastDraw c.opponent (play c hint tail) initialState) :
    ForcesAtLeastDraw c.opponent (play c hint tail) s := by
  induction inside with
  | start => exact safe
  | next inside move _ ih => exact onward inside move ih

theorem Exit.retains (exit : Exit c hint t)
    (safe : ForcesAtLeastDraw c.opponent (play c hint tail) initialState) :
    ForcesAtLeastDraw c.opponent (play c hint tail) t := by
  cases exit with
  | leave inside move => exact onward inside move (inside.retains safe)

private theorem empty (p : Position) : Frozen.freeze (freshState p) = noKeys := by
  funext k
  simp only [Frozen.freeze, freshState, noKeys, List.count_cons, List.count_nil]
  split <;> decide

theorem fresh_test (p : Position) (c : Color) :
    Frozen.test (freshState p) c = Frozen.wins noKeys c p 0 := by
  have once : repetitionCount (freshState p) = 1 := by simp [repetitionCount, freshState]
  rw [Frozen.test, if_pos ⟨by omega, .inr (by omega)⟩, empty]
  rfl

private theorem excludes {f : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent f s) : Frozen.test s c = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have win := Frozen.attack_wins yes
  cases c with
  | white =>
    obtain ⟨_, _, w, d⟩ := guarantees_vs_guarantees win safe
    rcases d with d | d <;> cases w <;> contradiction
  | black =>
    obtain ⟨_, _, d, w⟩ := guarantees_vs_guarantees safe win
    rcases d with d | d <;> cases w <;> contradiction

/-- These are independent tests of positions with fewer than 32 pieces.
    The reference search is finite and expensive. -/
def Clear (c : Color) (hint : Hint) : Prop :=
  ∀ t, Exit c hint t → Frozen.wins noKeys c t.position 0 = false

def reference (c : Color) (hint : Hint) : Strategy c.opponent :=
  play c hint (Frozen.defend noKeys c 0)

theorem Clear.safe (no : Clear c hint) :
    ForcesAtLeastDraw c.opponent (reference c hint) initialState := by
  change ForcesAtLeastDraw _ (play c hint (fun u => Frozen.defend noKeys c 0 (trim c u))) _
  apply join_fresh (tail := Frozen.defend noKeys c 0)
  intro t exit
  have loss : Frozen.test (freshState t.position) c ≠ true := by
    rw [fresh_test, no t exit]
    decide
  have safe := Frozen.refute_win loss
  have eq : Frozen.defend (Frozen.freeze (freshState t.position)) c
      (Frozen.claimLimit (freshState t.position)) = Frozen.defend noKeys c 0 := by
    funext u
    rw [empty]
    simp [Frozen.defend, Frozen.Request, noKeys]
  rwa [eq] at safe

theorem exact_criterion : Clear c hint ↔
    ∃ tail, ForcesAtLeastDraw c.opponent (play c hint tail) initialState := by
  constructor
  · exact fun no => ⟨_, no.safe⟩
  · rintro ⟨tail, safe⟩ t exit
    rw [← fresh_test]
    exact excludes (exit.replay (exit.retains safe))

/-- This construction requires both exit sets to be covered. -/
theorem fromExits {w b : Hint} (againstWhite : Clear .white w) (againstBlack : Clear .black b) :
    HasValue initialState .draw :=
  ⟨⟨_, againstBlack.safe⟩, ⟨_, againstWhite.safe⟩⟩

end SolveChess.Contact
