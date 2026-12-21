import SolveChess.Contact.Window
import SolveChess.Reflect.Guided

/-! # One mating strategy for several starting boards

A script receives the opponent's moves, with no starting position as
input. The adapter for the project's history-based Strategy interface
reconstructs the moves from consecutive keys. The checker verifies this
decoding at every legal reply as well as the actual draw conditions.
-/

namespace SolveChess.Reflect.Split.Develop.Script

open Horizon OpeningCertificate

inductive Plan where
  | play (d : Move) (edges : List (Move × Plan))

def Plan.choice : Plan → Move
  | .play d _ => d

def Plan.edges : Plan → List (Move × Plan)
  | .play _ es => es

/-- Only the opponent's move selects the continuation. -/
def Plan.reply (x : Plan) (a : Move) : Option Plan :=
  x.edges.lookup a

/-- Decode a move among the expected replies using the vacated source
    and changed destination. Ambiguities must pass the round-trip test. -/
def read (x : Plan) (p q : PositionKey) : Option Move :=
  (x.edges.find? fun e =>
    (p.board e.1.fromSq).isSome && (q.board e.1.fromSq).isNone &&
    p.board e.1.toSq != q.board e.1.toSq).map Prod.fst

def follow (root : Plan) (base : Nat) : List PositionKey → Plan
  | q :: p :: h =>
    if base ≤ h.length then
      let x := follow root base h
      ((read x p q).bind x.reply).getD x
    else root
  | _ => root

def player (c : Color) (root : Plan) (base : Nat) : Strategy c :=
  fun s => .move (follow root base s.history).choice

def allowed (s : GameState) : Bool :=
  decide (repetitionCount s < 3) && decide (s.halfMoveClock < 100)

/-- Count turns by the side playing the script, including the first.
    Extra edges are harmless. Each legal reply follows one fixed edge. -/
def check (c : Color) : Nat → GameState → Plan → Bool
  | 0, _, _ => false
  | n+1, s, x =>
    let t := stepState s x.choice
    let as := fastLegalMoves t.position
    decide (repetitionCount s < 5) && decide (s.halfMoveClock < 150) &&
      okMove s.position x.choice &&
      (Replay.mateB c t.position ||
        (allowed t && !as.isEmpty && as.all fun a =>
          let u := stepState t a
          read x (positionKey t.position) (positionKey u.position) == some a &&
            allowed u && (x.reply a).any (check c n u)))

variable {s t : GameState} {c : Color} {x root : Plan} {n base : Nat}

private theorem limits (ok : allowed t = true) :
    repetitionCount t < 5 ∧ t.halfMoveClock < 150 ∧ ¬ CanClaimDrawNow t := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at ok
  unfold CanClaimDrawNow
  omega

private theorem follow_start (h : List PositionKey) :
    follow root h.length h = root := by
  match h with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp [follow]; omega

private theorem follow_reply {a : Move} {y : Plan} (enough : base ≤ s.history.length)
    (here : follow root base s.history = x)
    (seen : read x (positionKey (stepState s x.choice).position)
      (positionKey (stepState (stepState s x.choice) a).position) = some a)
    (next : x.reply a = some y) :
    follow root base (stepState (stepState s x.choice) a).history = y := by
  change follow root base (_ :: _ :: s.history) = y
  rw [follow, if_pos enough, here]
  simp only [stepState] at seen ⊢
  simp [seen, next]

private theorem finish {f : Strategy c} (mate : Replay.mateB c t.position = true) :
    ¬ IsDeadPosition t.position ∧ ForcesBy c f t n := by
  obtain ⟨done, side⟩ := Replay.mateB_iff.mp mate
  have ended : ¬ Ongoing t := fun h => h.not_checkmate done
  refine ⟨fun h => not_checkmate_of_deadPosition h done, .terminal (.checkmate done) ?_, ?_⟩
  · change winnerOf t.position.sideToMove.opponent = winnerOf c
    exact congrArg _ side
  rintro (_ | ⟨m,ms⟩) line _ live
  · exact (ended live).elim
  · exact (ended line.1.1).elim

private theorem opp {f : Strategy c} (turn : t.position.sideToMove = c.opponent)
    (early : allowed t = true) (someMove : HasLegalMove t.position)
    (reply : ∀ a, IsLegalMove t.position a → allowed (stepState t a) = true ∧
      Ongoing (stepState t a) ∧ ForcesBy c f (stepState t a) n) :
    ¬ IsDeadPosition t.position ∧ ForcesBy c f t (n+1) := by
  obtain ⟨a, legal⟩ := someMove
  obtain ⟨few, soon, now⟩ := limits early
  have live := Ongoing.of_legalMove (s := t) legal
    (reply a legal).2.1.not_deadPosition few soon
  refine ⟨live.not_deadPosition, .oppTurn live turn (fun h => (now h).elim)
    (fun m leg h => ((limits (reply m leg).1).2.2 h).elim)
    (fun m leg => (reply m leg).2.2.1), ?_⟩
  rintro (_ | ⟨m,ms⟩) line permit going
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ ((reply m line.1.2).2.2.2 ms line.2 permit.2 going)

private theorem run (ok : check c n s x = true) (side : s.position.sideToMove = c)
    (enough : base ≤ s.history.length) (here : follow root base s.history = x) :
    Ongoing s ∧ ForcesBy c (player c root base) s (2*n - 1) := by
  induction n generalizing s x with
  | zero => contradiction
  | succ n ih =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, mem_fastLegalMoves_iff, beq_iff_eq,
      Option.any_eq_true] at ok
    obtain ⟨⟨⟨few,soon⟩,can⟩,tree⟩ := ok
    have leg := Contact.legal_ok can
    let t := stepState s x.choice
    have later : ¬ IsDeadPosition t.position ∧
        ForcesBy c (player c root base) t (2*n) := by
      rcases tree with mate | ⟨⟨early,has⟩,next⟩
      · exact finish mate
      have existsMove : HasLegalMove t.position := by
        cases e : fastLegalMoves t.position with
        | nil => exact absurd e (by simpa [t] using has)
        | cons a as => exact ⟨a,(mem_fastLegalMoves_iff _ _).mp (by simp [e])⟩
      obtain ⟨a,h⟩ := existsMove
      have positive : 0 < n := by
        obtain ⟨_,z,_,checked⟩ := next a h
        cases n with
        | zero => contradiction
        | succ => omega
      rw [show 2*n = 2*n-1+1 by omega]
      apply opp (by simp [stepState,applyMove,side]) early ⟨a,h⟩
      intro m legal
      obtain ⟨⟨seen,limit⟩,y,edge,pass⟩ := next m legal
      exact ⟨limit, ih pass (by simp [stepState,applyMove,side])
        (by simp only [stepState,List.length_cons]; omega)
        (follow_reply enough here seen edge)⟩
    have live := Ongoing.of_legalMove (s := s) leg later.1 few soon
    have pick : player c root base s = .move x.choice := by simp [player,here]
    rw [show 2*(n+1)-1 = 2*n+1 by omega]
    refine ⟨live,.ownMove live side pick leg later.2.1,?_⟩
    rintro (_ | ⟨m,ms⟩) line permit going
    · exact Nat.zero_lt_succ _
    · cases Action.move.inj (pick.symm.trans (permit.1 side))
      exact Nat.succ_lt_succ (later.2.2 ms line.2 permit.2 going)

theorem sound (ok : check c n s x = true) (side : s.position.sideToMove = c) :
    Ongoing s ∧ ForcesBy c (player c x s.history.length) s (2*n - 1) :=
  run ok side (Nat.le_refl _) (follow_start _)

private theorem move_ok {p : Position} {m : Move} : okMove p m = true ↔ IsLegalMove p m := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff]
  rfl

private theorem can {u v : GameState} (same : Contact.SameGame u v) :
    allowed u = allowed v := by simp only [allowed, same.reps, same.clock]

private theorem copy (ok : check c n s x = true)
    (few : repetitionCount t < 5) (soon : t.halfMoveClock < 150)
    (leg : IsLegalMove t.position x.choice)
    (same : Contact.SameGame (stepState s x.choice) (stepState t x.choice)) :
    check c n t x = true := by
  induction n generalizing s t x with
  | zero => contradiction
  | succ n ih =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, mem_fastLegalMoves_iff, beq_iff_eq,
      Option.any_eq_true, move_ok] at ok ⊢
    refine ⟨⟨⟨few,soon⟩,leg⟩,?_⟩
    rw [← same.pos]
    rcases ok.2 with mate | ⟨⟨early,has⟩,next⟩
    · exact .inl mate
    refine .inr ⟨⟨(can same).symm.trans early,has⟩,?_⟩
    intro a legal
    have u := same.step legal
    obtain ⟨⟨seen,limit⟩,y,edge,pass⟩ := next a legal
    refine ⟨⟨by rwa [← u.pos], (can u).symm.trans limit⟩, y, edge, ?_⟩
    obtain ⟨low,clock,_⟩ := limits ((can u).symm.trans limit)
    have move : IsLegalMove (stepState (stepState s x.choice) a).position y.choice := by
      cases n with
      | zero => contradiction
      | succ =>
        simp only [check, Bool.and_eq_true, move_ok] at pass
        exact pass.1.2
    exact ih pass low clock (u.pos ▸ move) (u.step move)

/-- A verified script can start after a different sequence of moves.
    Only counts since the last clock reset matter. The first move
    of the script may leave the clock running. -/
theorem atWindow (ok : check c n s x = true) (side : s.position.sideToMove = c)
    (old : ReachableState s) (reach : ReachableState t)
    (key : positionKey s.position = positionKey t.position)
    (clock : s.halfMoveClock = t.halfMoveClock)
    (counts : ∀ k, (Contact.window s).history.count k = (Contact.window t).history.count k) :
    Ongoing t ∧ ForcesBy c (player c x t.history.length) t (2*n-1) := by
  have live := (sound ok side).1
  have before : IsLegalMove s.position x.choice := by
    cases n with
    | zero => contradiction
    | succ =>
      simp only [check, Bool.and_eq_true, move_ok] at ok
      exact ok.1.2
  have after := (isLegalMove_iff_of_positionKey_eq key _).mp before
  have left := Contact.window_same old
  have right := Contact.window_same reach
  have reps : repetitionCount s = repetitionCount t := by
    rw [left.reps, right.reps]
    change (Contact.window s).history.count (positionKey s.position) =
      (Contact.window t).history.count (positionKey t.position)
    rw [key, counts]
  have middle : Contact.SameGame (stepState (Contact.window s) x.choice)
      (stepState (Contact.window t) x.choice) := by
    have board : s.position.board = t.position.board := congrArg PositionKey.board key
    refine ⟨applyMove_eq_of_positionKey_eq key _, ?_, ?_⟩
    · simp only [stepState, Contact.window, Frozen.reset_eq, isPawnMove, board, clock]
    · intro k _
      have equal : applyMove (Contact.window s).position x.choice =
          applyMove (Contact.window t).position x.choice := applyMove_eq_of_positionKey_eq key _
      simp only [stepState, List.count_cons, equal, counts]
  have same := ((left.step before).trans middle).trans (right.step after).symm
  exact sound (copy ok (reps ▸ live.repetitionCount_lt) (clock ▸ live.halfMoveClock_lt)
    after same) ((congrArg PositionKey.sideToMove key).symm.trans side)

private theorem singleton (reach : ReachableState s) (zero : s.halfMoveClock = 0) :
    (Contact.window s).history = [positionKey s.position] := by
  unfold Contact.window
  rw [zero]
  cases reach <;> rfl

/-- At clock zero the position key alone fixes the relevant history. -/
theorem atZero (ok : check c n s x = true) (side : s.position.sideToMove = c)
    (old : ReachableState s) (zero : s.halfMoveClock = 0)
    (reach : ReachableState t) (now : t.halfMoveClock = 0)
    (key : positionKey s.position = positionKey t.position) :
    Ongoing t ∧ ForcesBy c (player c x t.history.length) t (2*n-1) := by
  apply atWindow ok side old reach key (zero.trans now.symm)
  intro k
  rw [singleton old zero, singleton reach now, key]

/-- The first reset lets the same script start at any live arrival.
    This applies even when the full history and move number change. -/
theorem reuse (ok : check c n s x = true) (side : s.position.sideToMove = c)
    (old : ReachableState s) (reset : resetsHalfMoveClock s.position x.choice = true)
    (reach : ReachableState t) (live : Ongoing t)
    (eq : positionKey s.position = positionKey t.position) :
    ForcesBy c (player c x t.history.length) t (2*n-1) := by
  have before : IsLegalMove s.position x.choice := by
    cases n with
    | zero => contradiction
    | succ =>
      simp only [check, Bool.and_eq_true, move_ok] at ok
      exact ok.1.2
  have after := (isLegalMove_iff_of_positionKey_eq eq _).mp before
  have reset' : resetsHalfMoveClock t.position x.choice = true := by
    have board : s.position.board = t.position.board := congrArg PositionKey.board eq
    simpa only [Frozen.reset_eq, isPawnMove, board] using reset
  have left := Contact.reset_same old before reset
  rw [applyMove_eq_of_positionKey_eq eq] at left
  have same := left.trans (Contact.reset_same reach after reset').symm
  exact (sound (copy ok live.repetitionCount_lt live.halfMoveClock_lt after same)
    ((congrArg PositionKey.sideToMove eq).symm.trans side)).2

/-- Reflect the program once for the entire group. No choice depends
    on the identity of the starting position. -/
def mirror : Nat → Plan → Plan
  | 0, x => x
  | n+1, .play d es => .play (move d) (es.map fun (a,t) => (move a, mirror n t))

def budget (xs : List Threats.Attack) :=
  xs.foldl (fun k x => max k (x.plan.depth + 1)) 0

def fits (c : Color) (n : Nat) (s : GameState) (p : Plan) :=
  s.position.sideToMove == c && resetsHalfMoveClock s.position p.choice && check c n s p

def batch (xs : List Threats.Attack) (p : Plan) : Bool :=
  let q := mirror (budget xs) p
  xs.all fun x =>
    fits .black (x.plan.depth+1) (endOf x.plan.direct.dropLast) p &&
    fits .white (x.plan.depth+1) (endOf x.plan.split.dropLast) q

def Solves (c : Color) (p : Plan) (s : GameState) (n : Nat) : Prop :=
  ReachableState s ∧ ForcesBy c (player c p s.history.length) s (2*n+1) ∧
  ∀ t, ReachableState t → Ongoing t → positionKey s.position = positionKey t.position →
    ForcesBy c (player c p t.history.length) t (2*n+1)

private theorem solves (reach : ReachableState s) (ok : fits c (n+1) s x = true) :
    Solves c x s n := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨side,reset⟩,won⟩ := ok
  unfold Solves
  rw [show 2*n+1 = 2*(n+1)-1 by omega]
  exact ⟨reach, (sound won side).2, fun _ => reuse won side reach reset⟩

/-- A single script serves every member, reflected for the other orientation.
    Each member keeps its individual deadline on every live arrival. -/
theorem together {xs : List Threats.Attack} {p : Plan} {a : Threats.Attack}
    (ok : batch xs p = true) (mem : a ∈ xs) :
    Solves .black p (endOf a.plan.direct.dropLast) a.plan.depth ∧
    Solves .white (mirror (budget xs) p) (endOf a.plan.split.dropLast) a.plan.depth := by
  obtain ⟨left,right,_⟩ := Threats.defendAttacks a mem
  have pass := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok a mem)
  exact ⟨solves left pass.1, solves right pass.2⟩

end SolveChess.Reflect.Split.Develop.Script
