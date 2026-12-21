import SolveChess.Reflect.Script
import SolveChess.Reflect.AdvanceBook
import SolveChess.Reflect.OneEscape

/-! # Checking the next move after a single escape

A defender must play two specified moves, the second only if the
opponent chooses the escape. Discharge attacks by shared mating
scripts and transfer duplicates between the remaining requests.
-/

namespace SolveChess.Reflect.Split.Develop.FollowUp

open Horizon OpeningCertificate Intercept AdvanceBook Converge

structure Choice where
  line : Line
  next : Move
  witness : List Move
  shared : List (Move × Nat × Move)

def Choice.reply (x : Choice) : Reply :=
  ⟨x.line.first, x.line.tail ++ [x.line.checkMove, x.line.block], x.next,
    x.witness, [], x.shared⟩

/-- Reflect the whole script once, even for starts with a shorter deadline. -/
structure Program where
  depth : Nat
  plan : Script.Plan

def Program.other (p : Program) := Script.mirror p.depth p.plan

structure Win where
  attack : Move
  turns : Nat
  program : Program

def Win.check (x : Choice) (w : Win) : Bool :=
  let s := stepState x.reply.left w.attack
  let t := stepState x.reply.right (move w.attack)
  okMove x.reply.left.position w.attack && okMove x.reply.right.position (move w.attack) &&
    s.position.sideToMove == .black && t.position.sideToMove == .white &&
    Script.check .black w.turns s w.program.plan &&
    Script.check .white w.turns t w.program.other

def Won (c : Color) (s : GameState) (p : Script.Plan) (n : Nat) :=
  Ongoing s ∧ ForcesBy c (Script.player c p s.history.length) s (2*n-1)

theorem win {x : Choice} {w : Win} (pass : w.check x = true) :
    IsLegalMove x.reply.left.position w.attack ∧
    IsLegalMove x.reply.right.position (move w.attack) ∧
    Won .black (stepState x.reply.left w.attack) w.program.plan w.turns ∧
    Won .white (stepState x.reply.right (move w.attack)) w.program.other w.turns := by
  simp only [Win.check, Bool.and_eq_true, beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨⟨a,b⟩,s⟩,t⟩,p⟩,q⟩ := pass
  exact ⟨Contact.legal_ok a, Contact.legal_ok b, Script.sound p s, Script.sound q t⟩

structure Case where
  choice : Choice
  wins : List Win

def Case.remaining (x : Case) :=
  x.choice.reply.pending.filter fun a => !(x.wins.map Win.attack).contains a

def Case.checked (x : Case) := x.wins.all (Win.check x.choice)

def replies (xs : List Case) := xs.map (fun x => x.choice.reply)

def Remaining (xs : List Case) :=
  ∀ x ∈ xs, ∀ a ∈ x.remaining, x.choice.reply.need a

def correct (xs : List Case) :=
  (replies xs).all Reply.prepared && (replies xs).all (accounts (replies xs)) &&
    xs.all fun x => testReset x.choice.line

private theorem after_escape {xs : List Case} (ok : correct xs = true)
    (paid : xs.all Case.checked = true) :
    (∀ x ∈ xs, x.choice.reply.usable) ↔ Remaining xs := by
  simp only [correct, Bool.and_eq_true] at ok
  have h := exact_requests ok.1.1 ok.1.2
  simp only [replies, Pending, List.forall_mem_map] at h
  rw [h]
  constructor
  · exact fun all x mem a ha => all x mem a (List.mem_filter.mp ha).1
  intro rest x mem a ha
  by_cases won : a ∈ x.wins.map Win.attack
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp won
    have test := List.all_eq_true.mp paid x mem
    have here := win (x := x.choice) (w := w) (List.all_eq_true.mp test w hw)
    exact .inl ⟨_,here.2.2.1.2.1.toForcesAtLeastDraw⟩
  exact rest x mem a (List.mem_filter.mpr ⟨ha,by simp [won]⟩)

/-- Consult a chosen player anew on every turn. A player only needs
    to work at the state where its action is taken. -/
private theorem consult {c : Color} (pick : GameState → Strategy c.opponent)
    (ok : ∀ s, Safe c s → ForcesAtLeastDraw c.opponent (pick s) s)
    {s : GameState} (safe : Safe c s) :
    ForcesAtLeastDraw c.opponent (fun t => pick t t) s := by
  cases ok s safe with
  | terminal outcome h => exact .terminal outcome h
  | ownDrawNow live turn act claim h => exact .ownDrawNow live turn act claim h
  | ownDrawWithMove live turn act leg claim h =>
    exact .ownDrawWithMove live turn act leg claim h
  | ownMove live turn act leg next =>
    exact .ownMove live turn act leg (consult pick ok ⟨_,next⟩)
  | oppTurn live turn now after all =>
    exact .oppTurn live turn now after fun m leg => consult pick ok ⟨_,all m leg⟩
termination_by stateMeasure s
decreasing_by all_goals exact stateMeasure_lt_of_ongoing live leg


/-- Prefer the move proposed at each state whenever a non-losing
    player can choose it. The resulting strategy works simultaneously
    at every state where any defense is possible. -/
theorem prefer (c : Color) (d : GameState → Move) :
    ∃ g : Strategy c.opponent,
      (∀ s, Safe c s → ForcesAtLeastDraw c.opponent g s) ∧
      (∀ s, Uses c s (d s) → g s = .move (d s)) := by
  classical
  let pick := fun s => if h : Uses c s (d s) then h.choose else restart c
  have ok (s) (h : Safe c s) : ForcesAtLeastDraw c.opponent (pick s) s := by
    unfold pick
    split
    next u => exact u.choose_spec.2
    exact restart_safe (safe_iff.mp h)
  refine ⟨_,fun _ safe => consult pick ok safe,?_⟩
  intro s h
  simpa only [pick, dif_pos h] using h.choose_spec.1

def Follows (c : Color) (g : Strategy c.opponent) (r : Route) (d : Move) :=
  g r.before = .move r.checkMove ∧ g r.last = .move d ∧
    ForcesAtLeastDraw c.opponent g r.before

/-- Both choices are made by one non-losing strategy. The second
    choice is prescribed only along the stated escape. -/
def Plays (c : Color) (r : Route) (d : Move) :=
  ∃ g, Follows c g r d

private theorem combine {c : Color} {r : Route} {d : Move}
    (one : Uses c r.before r.checkMove) (two : Uses c r.last d) :
    Plays c r d := by
  let choice := fun s : GameState =>
    if s.history.length = r.before.history.length then r.checkMove else d
  obtain ⟨g,good,play⟩ := prefer c choice
  have atFirst : choice r.before = r.checkMove := if_pos rfl
  have atLast : choice r.last = d := by
    apply if_neg
    simp only [Route.last, Route.choice, stepState, List.length_cons]
    omega
  refine ⟨g, ?_, ?_, good _ ⟨_,one.choose_spec.2⟩⟩
  · rw [← atFirst]
    exact play _ (atFirst.symm ▸ one)
  · rw [← atLast]
    exact play _ (atLast.symm ▸ two)

private theorem second_move {c : Color} {r : Route} {d : Move}
    (ok : Ready c (r.start ++ [r.checkMove,r.block]) d) (h : Plays c r d) :
    Uses c r.last d := by
  obtain ⟨g,first,second,hold⟩ := h
  have path : LegalLine initialState ((r.start ++ [r.checkMove]) ++ [r.block]) := by
    simpa using ok.path
  obtain ⟨pre,escape⟩ := Finish.Guard.lastLegal path
  obtain ⟨_,played⟩ := Finish.Guard.lastLegal pre
  have step : IsLegalAction r.choice (.move r.block) := by
    simpa [Route.choice, Route.before, endOf] using escape
  have turn : r.choice.position.sideToMove.opponent = c.opponent := by
    simpa [Route.choice, Route.before, endOf, stepState, applyMove] using ok.turn
  have allow : Permits c.opponent g r.before [r.checkMove,r.block] := by
    refine ⟨fun _ => first,fun side => ?_,trivial⟩
    exact (Color.self_ne_opponent _ (side.trans turn.symm)).elim
  exact ⟨g,second,restrict (ms := [r.checkMove,r.block]) hold ⟨played,step,trivial⟩ allow⟩

def Choice.both (x : Choice) :=
  Plays .white x.line.direct x.next ∧ Plays .black x.line.other (move x.next)

private theorem usable_iff {x : Choice} : x.reply.usable ↔
      Uses .white x.line.direct.last x.next ∧ Uses .black x.line.other.last (move x.next) := by
  simp [Reply.usable, Choice.reply, Reply.direct, Reply.other, directLine, splitLine,
      endOf, Line.direct, Line.other, Route.last, Route.choice, Route.before]

private theorem prescribed {x : Choice}
    (test : testReset x.line = true) (ready : x.reply.prepared = true) :
    x.both ↔ x.reply.usable := by
  simp only [Reply.prepared, Bool.and_eq_true] at ready
  have left : Ready .white (x.line.direct.start ++ [x.line.direct.checkMove,x.line.direct.block])
      x.next := by
    simpa [Choice.reply, Reply.direct, directLine, Line.direct] using Intercept.prepared ready.1.1
  have right : Ready .black (x.line.other.start ++ [x.line.other.checkMove,x.line.other.block])
      (move x.next) := by
    simpa [Choice.reply, Reply.other, splitLine, Line.other] using Intercept.prepared ready.1.2
  rw [usable_iff]
  constructor
  · exact fun h => ⟨second_move left h.1, second_move right h.2⟩
  rintro ⟨a,b⟩
  have escape : x.line.escape := .inl ⟨_,a.choose_spec.2⟩
  obtain ⟨l,r⟩ := one_escape test
  simp only [testReset, Bool.and_eq_true] at test
  obtain ⟨hl,hr,_⟩ := Converge.shared test.1.1.1
  exact ⟨combine ((l _ hl.source hl.played.1 rfl).mpr escape) a,
         combine ((r _ hr.source hr.played.1 rfl).mpr escape) b⟩

/-- Necessary and sufficient for committing to both moves on each
    recorded line. Each remaining attack may use either history. -/
theorem exact_requests {xs : List Case} (ok : correct xs = true)
    (paid : xs.all Case.checked = true) :
    (∀ x ∈ xs, x.choice.both) ↔ Remaining xs := by
  rw [← after_escape ok paid]
  simp only [correct, Bool.and_eq_true, replies, List.all_eq_true, List.forall_mem_map] at ok
  exact forall_congr' fun x => forall_congr' fun h => prescribed (ok.2 x h) (ok.1.1 x h)

def Joint (xs : List Case) :=
  ∃ (black : Strategy .black) (white : Strategy .white), ∀ x ∈ xs,
    Follows .white black x.choice.line.direct x.choice.next ∧
    Follows .black white x.choice.line.other (move x.choice.next)

def Fits (d : GameState → Move) (r : Route) (m : Move) :=
  d r.before = r.checkMove ∧ d r.last = m

/-- The same pair of players can meet all the commitments if the
    prescriptions agree wherever they overlap. -/
theorem joint {xs : List Case} (ok : correct xs = true) (paid : xs.all Case.checked = true)
    (d e : GameState → Move)
    (fits : ∀ x ∈ xs, Fits d x.choice.line.direct x.choice.next ∧
      Fits e x.choice.line.other (move x.choice.next)) :
    Joint xs ↔ Remaining xs := by
  constructor
  · rintro ⟨black,white,h⟩
    exact (exact_requests ok paid).mp fun x mem =>
      ⟨⟨black,(h x mem).1⟩,⟨white,(h x mem).2⟩⟩
  intro rest
  obtain ⟨black,bgood,bplay⟩ := prefer .white d
  obtain ⟨white,wgood,wplay⟩ := prefer .black e
  refine ⟨black,white,?_⟩
  intro x mem
  obtain ⟨⟨b,bfirst,_,bs⟩,⟨w,wfirst,_,ws⟩⟩ := (exact_requests ok paid).mpr rest x mem
  have next := (after_escape ok paid).mpr rest x mem
  rw [usable_iff] at next
  obtain ⟨⟨b1,b2⟩,⟨w1,w2⟩⟩ := fits x mem
  rw [Follows, Follows, ← w1, ← w2, ← b1, ← b2]
  exact ⟨⟨bplay _ (b1.symm ▸ ⟨b,bfirst,bs⟩), bplay _ (b2.symm ▸ next.1), bgood _ ⟨b,bs⟩⟩,
    ⟨wplay _ (w1.symm ▸ ⟨w,wfirst,ws⟩), wplay _ (w2.symm ▸ next.2), wgood _ ⟨w,ws⟩⟩⟩

end SolveChess.Reflect.Split.Develop.FollowUp
