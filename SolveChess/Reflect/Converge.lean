import SolveChess.Reflect.Escape
import SolveChess.ClockProfile
import SolveChess.Replay

/-! # Forcing several lines into one position

Each defender plays a specified move. Every reply except the one
leading to the shared key loses by immediate mate. The clocks at
that key can differ. A forced win for the attacker at any source
would imply a win at the earliest clock.
-/

namespace SolveChess.Reflect.Split.Develop.Converge

open Bounds Horizon Frozen OpeningCertificate

structure Route where
  start : List Move
  checkMove : Move
  block : Move
  finish : Move

def Route.before (r : Route) := endOf r.start
def Route.choice (r : Route) := stepState r.before r.checkMove
def Route.last (r : Route) := stepState r.choice r.block

structure Line where
  first : Move
  tail : List Move
  checkMove : Move
  block : Move
  finish : Move

def Line.direct (r : Line) : Route :=
  ⟨directLine 4 r.first r.tail, r.checkMove, r.block, r.finish⟩

def Line.other (r : Line) : Route :=
  ⟨splitLine 4 r.first r.tail, move r.checkMove, move r.block, move r.finish⟩

def check (c : Color) (p : Position) (k : Nat) (r : Route) : Bool :=
  let s := r.before
  let q := r.choice
  let ms := fastLegalMoves q.position
  let t := r.last
  Queen.legalFast initialState (r.start ++ [r.checkMove]) && once s && once q &&
    s.position.sideToMove == c.opponent && q.position.sideToMove == c &&
    decide (q.halfMoveClock < 99) && ms.contains r.block && ms.length == 2 &&
    ms.any (· != r.block) &&
    sameKey (positionKey t.position) (positionKey p) && decide (k ≤ t.halfMoveClock) &&
    ms.all fun a =>
      let u := stepState q a
      once u && (a == r.block || (decide (u.halfMoveClock < 150) &&
        decide (u.position.sideToMove = c.opponent) &&
        !decide (OnlyNonAdjacentKings u.position.board) && okMove u.position r.finish &&
        Replay.mateB c.opponent (applyMove u.position r.finish)))

def pair (p : Position) (k : Nat) (r : Line) : Bool :=
  check .white p k r.direct && check .black (pos p) k r.other

/-- Exact value at the choice, then a one-sided implication back to the start.
    The defender may have a still better first move. -/
structure Result (c : Color) (p : Position) (k : Nat) (r : Route) : Prop where
  source : ReachableState r.before
  played : IsLegalAction r.before (.move r.checkMove)
  choice : ReachableState r.choice
  count : (fastLegalMoves r.choice.position).length = 2
  last : ReachableState r.last
  key : positionKey r.last.position = positionKey p
  clock : k ≤ r.last.halfMoveClock
  mate : ∀ a, IsLegalMove r.choice.position a → a ≠ r.block →
    let u := stepState r.choice a
    IsLegalMove u.position r.finish ∧ Mate c.opponent (applyMove u.position r.finish)
  exactValue : ∀ o, HasValue r.choice o ↔ HasValue r.last o
  atClock : ∀ d, Frozen.test r.choice d = true ↔ wins noKeys d p r.last.halfMoveClock = true
  needed : Frozen.test r.before c = true → wins noKeys c p k = true

private theorem afterMove {s : GameState} {c : Color} {m : Move}
    (first : once s = true) (second : once (stepState s m) = true)
    (side : s.position.sideToMove = c.opponent) (leg : IsLegalMove s.position m)
    (win : Frozen.test s c = true) : Frozen.test (stepState s m) c = true := by
  rw [once_test first, wins_spec] at win
  rw [once_test second]
  rcases win with mat | ⟨_, _, _, _, all⟩
  · exact (mat.1.2 ⟨m,leg⟩).elim
  rw [if_neg (by simp [side])] at all
  rcases good_iff.mp (all m leg) with mate | ⟨_, _, w⟩
  · exact mate_wins mate _ _
  exact w

theorem sound {c : Color} {p : Position} {k : Nat} {r : Route}
    (ok : check c p k r = true) : Result c p k r := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
    List.any_eq_true, bne_iff_ne, List.all_eq_true, mem_fastLegalMoves_iff, sameKey_iff,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Replay.mateB_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨path, first⟩, second⟩, side⟩, turn⟩, soon⟩, keep⟩, count⟩, alt⟩, key⟩, clock⟩, all⟩ := ok
  have loss (a : Move) (leg : IsLegalMove r.choice.position a) (ne : a ≠ r.block) :
      wins noKeys c.opponent (stepState r.choice a).position
        (stepState r.choice a).halfMoveClock = true := by
    obtain ⟨⟨⟨⟨early, who⟩, pieces⟩, legal⟩, mate⟩ := (all a leg).2.resolve_left ne
    have play := Contact.legal_ok legal
    apply wins_spec.mpr
    refine .inr ⟨early, .inl who, ⟨_,play⟩, pieces, ?_⟩
    rw [if_pos who]
    exact ⟨_,play,good_iff.mpr (.inl mate)⟩
  obtain ⟨a, leg, ne⟩ := alt
  have alive : ¬ IsDeadPosition r.choice.position := by
    intro dead
    apply Frozen.not_dead (loss a leg ne)
    rintro ⟨q, line, mat⟩
    exact dead ⟨q, .step a leg line, mat⟩
  have rep : repetitionCount r.choice < 2 := count_lt second _
  have live := Ongoing.of_legalMove leg (Frozen.not_dead (loss a leg ne)) (by omega) (by omega)
  have reached : (r.start ++ [r.checkMove]).foldl stepState initialState = r.choice := by
    simp [Route.choice, Route.before, endOf]
  have legal := legal_to_live (Queen.fast_prefix path) (reached.symm ▸ second) (by rw [reached]; exact alive)
  obtain ⟨prefixLine, played⟩ := Finish.Guard.lastLegal legal
  have eq := Escape.preserve second soon (fun bare => alive bare.dead) (fun m h => (all m h).1)
    keep (fun b hb h => by rw [once_test (all b hb).1, turn]; exact loss b hb h)
  have atClock (d : Color) :
      Frozen.test r.choice d = true ↔ wins noKeys d p r.last.halfMoveClock = true := by
    have fresh : once r.last = true := (all r.block keep).1
    rw [← wins_congr key, ← once_test fresh, Frozen.test_iff, Frozen.test_iff]
    cases d
    · exact eq .whiteWins
    · exact eq .blackWins
  have reach := ReachableState.replay .initial legal
  rw [reached] at reach
  refine ⟨.replay .initial prefixLine, played, reach, count, .step _ reach live keep,
    key, clock, ?_, eq, atClock, ?_⟩
  · intro b hb ne
    obtain ⟨⟨_, moveOK⟩, mate⟩ := (all b hb).2.resolve_left ne
    exact ⟨Contact.legal_ok moveOK,mate⟩
  intro win
  exact wins_mono ((atClock c).mp (afterMove first second side played.2 win)) clock fun _ h => h

theorem shared {r : Line} {p : Position} {k : Nat} (ok : pair p k r = true) :
    Result .white p k r.direct ∧ Result .black (pos p) k r.other ∧
    (Frozen.test r.direct.before .white = true ∨ Frozen.test r.other.before .black = true →
      wins noKeys .white p k = true) := by
  have a := sound ((Bool.and_eq_true _ _).mp ok).1
  have b := sound ((Bool.and_eq_true _ _).mp ok).2
  exact ⟨a,b, fun h => h.elim a.needed fun w => (wins_iff (c := .white)).mp (b.needed w)⟩

end SolveChess.Reflect.Split.Develop.Converge
