import SolveChess.Reflect.InterceptPlay
import SolveChess.Reflect.PromotionPair

/-! The two ways back to a position where promotion was inevitable. -/

namespace SolveChess.Reflect.Split.Develop.Intercept

open Square Horizon OpeningCertificate

set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option Elab.async false

def early : List Move :=
  [⟨h2,h4,none⟩, ⟨f8,b4,none⟩, ⟨h4,h5,none⟩, ⟨d8,g5,none⟩, ⟨h5,h6,none⟩]

def late : List Move :=
  [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h4,none⟩, ⟨f8,b4,none⟩, ⟨h4,h5,none⟩,
   ⟨g8,f6,none⟩, ⟨h5,h6,none⟩, ⟨f6,g8,none⟩, ⟨d5,c3,none⟩]

def take : Move := ⟨g8,h6,none⟩
def direct (ms : List Move) := directLine 4 ⟨b1,c3,none⟩ ms
def other (ms : List Move) := splitLine 4 ⟨b1,c3,none⟩ ms
def afterDirect (ms : List Move) := stepState (endOf (direct ms)) take
def afterOther (ms : List Move) := stepState (endOf (other ms)) (move take)

def evidence (ms path : List Move) : Bool :=
  ready .white (direct ms) take path && ready .black (other ms) (move take) (path.map move) &&
    together (afterDirect ms) (afterOther ms) &&
    (fastLegalMoves (afterDirect ms).position).length == 24 &&
    (fastLegalMoves (afterOther ms).position).length == 24 &&
    (afterDirect ms).halfMoveClock == 0 && (afterOther ms).halfMoveClock == 0

def Result (ms : List Move) : Prop :=
  Ready .white (direct ms) take ∧ Ready .black (other ms) (move take) ∧
  (fastLegalMoves (afterDirect ms).position).length = 24 ∧
  (fastLegalMoves (afterOther ms).position).length = 24 ∧
  (afterDirect ms).halfMoveClock = 0 ∧ (afterOther ms).halfMoveClock = 0 ∧
  ((Uses .white (endOf (direct ms)) take ∧ Uses .black (endOf (other ms)) (move take)) ↔
   EitherOrder (afterDirect ms) (afterOther ms))

theorem result {ms path : List Move} (ok : evidence ms path = true) : Result ms := by
  simp only [evidence, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨x,y⟩,both⟩,na⟩,nb⟩,ca⟩,cb⟩ := ok
  exact ⟨prepared x,prepared y,na,nb,ca,cb,exact_pair (prepared x) (prepared y) both⟩

def mate : List Move := [⟨f2,f3,none⟩,⟨g5,g3,none⟩]

theorem first : Result early := result (path := mate) (by decide +kernel)

theorem second : Result late :=
  result (path := [⟨c3,b1,none⟩,⟨d8,g5,none⟩] ++ mate) (by decide +kernel)

def push : List Move := [⟨f2,f3,none⟩,⟨f2,f4,none⟩]
def finish : Move := ⟨g5,g3,none⟩

def mateNow (c : Color) (s : GameState) (d : Move) : Bool :=
  Reuse.unique s && decide (s.halfMoveClock < 150) &&
    s.position.sideToMove == c && !decide (OnlyNonAdjacentKings s.position.board) &&
    okMove s.position d && Replay.mateB c (applyMove s.position d)

theorem win {c : Color} {s : GameState} {d : Move} (ok : mateNow c s d = true) :
    IsLegalMove s.position d ∧ Frozen.Mate c (applyMove s.position d) ∧
    ∃ g, ForcesWin c g s := by
  simp only [mateNow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Replay.mateB_iff] at ok
  obtain ⟨⟨⟨⟨⟨one,soon⟩,side⟩,pieces⟩,leg⟩,done⟩ := ok
  have can := Contact.legal_ok leg
  refine ⟨can,done,Frozen.test_iff.mp ?_⟩
  rw [once_test (Reuse.once_of_unique one)]
  apply Frozen.wins_spec.mpr
  refine .inr ⟨soon, .inl side, ⟨_,can⟩,pieces,?_⟩
  rw [if_pos side]
  exact ⟨_,can,Frozen.good_iff.mpr (.inl done)⟩

def here := afterDirect early
def there := afterOther early

theorem punish (m : Move) (mem : m ∈ push) :
    (IsLegalMove here.position m ∧ IsLegalMove there.position (move m)) ∧
    (∃ g, ForcesWin .black g (stepState here m)) ∧
    (∃ g, ForcesWin .white g (stepState there (move m))) := by
  have all : (push.all fun a => okMove here.position a && okMove there.position (move a) &&
      mateNow .black (stepState here a) finish &&
      mateNow .white (stepState there (move a)) (move finish)) = true := by decide +kernel
  have pass := List.all_eq_true.mp all _ mem
  simp only [Bool.and_eq_true] at pass
  exact ⟨⟨Contact.legal_ok pass.1.1.1,Contact.legal_ok pass.1.1.2⟩,
    (win pass.1.2).2.2,(win pass.2).2.2⟩

theorem remaining :
    (Uses .white (endOf (direct early)) take ∧ Uses .black (endOf (other early)) (move take)) ↔
    ∀ a, IsLegalMove here.position a → a ∉ push →
      Safe .white (stepState here a) ∨ Safe .black (stepState there (move a)) := by
  rw [first.2.2.2.2.2.2]
  refine ⟨fun ok a leg _ => ok a leg, fun ok a leg => ?_⟩
  by_cases p : a ∈ push
  · obtain ⟨g, won⟩ := (punish a p).2.1
    exact .inl ⟨g,won.toForcesAtLeastDraw⟩
  exact ok _ leg p

#guard ((fastLegalMoves here.position).filter (fun a => !push.contains a)).length == 22

/-- info: 'SolveChess.Reflect.Split.Develop.Intercept.remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remaining

#guard !prevent (endOf Promotion.direct).position
#guard !prevent (endOf Promotion.other).position

/-- info: 'SolveChess.Reflect.Split.Develop.Intercept.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first

/-- info: 'SolveChess.Reflect.Split.Develop.Intercept.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second

/-- info: 'SolveChess.Reflect.Split.Develop.Intercept.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

/-- info: 'SolveChess.Reflect.Split.Develop.Reuse.afterReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reuse.afterReduction

end SolveChess.Reflect.Split.Develop.Intercept
