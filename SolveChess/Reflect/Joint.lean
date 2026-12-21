import SolveChess.Reflect.JointData
import SolveChess.Reflect.FinishFirst
import SolveChess.Reflect.Quiet

/-! # Play both the earlier and the newly discovered counterattacks -/

namespace SolveChess.Reflect.Split.Develop.OpeningReplay

open Bounds Horizon Finish.Ranked

def joint : Defense := merge augmented (indexed _ (Finish.closed Finish.Joint.passed))

def allPlans := library ++ Finish.Joint.plans

theorem allOK : allPlans.all Finish.Case.check = true := by
  simp only [allPlans, List.all_append, libraryOK, Finish.Joint.passed, Bool.and_self]

def jointIndex := (entries allPlans).map fun (p,v) => (Replay.code p, v)
def jointRating : Lower := fun p => lookup (Replay.code p) jointIndex
def jointBlack := Finish.Ranked.play .black jointRating
def jointWhite := Finish.Ranked.play .white (jointRating ∘ pos)

private theorem rating_eq : jointRating = table allPlans := by
  unfold jointRating jointIndex table score
  rfl

/-- Transpositions can switch to a faster win without extending
    the original deadline in either move order. -/
theorem jointWins {x : Finish.Case} (mem : x ∈ allPlans) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black jointBlack (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white jointWhite (endOf x.split) (2*x.depth)) := by
  unfold jointBlack jointWhite
  rw [rating_eq]
  exact Finish.Ranked.both allOK mem

/-- The first move into the library is part of the win. -/
theorem jointAttack {x : Finish.Case} (mem : x ∈ allPlans) :
    Finish.Guard.Starts x.direct .black jointBlack (2*x.depth) ∧
    Finish.Guard.Starts x.split .white jointWhite (2*x.depth) :=
  Finish.Guard.enterChecked (List.all_eq_true.mp allOK x mem)
    (jointWins mem).1.2 (jointWins mem).2.2

theorem joint_subset (book : Book) {e : Entry} (mem : e ∈ scan joint book) :
    e ∈ scan augmented book :=
  (merge_sub augmented _ book mem).1

def jointBound : Upper :=
  preferZero augmentedBound (indexBound (indexKeys (Finish.collect Finish.Joint.plans)))

theorem jointBound_eq : joint.bound = jointBound := by
  simp only [jointBound, joint, merge, augmentedBound_eq, indexed]

def finishJoint (book : Book) (checked : Develop.check book = true)
    (done : scan joint book = []) : WeakSolution :=
  solveWith jointBound joint jointBound_eq book checked
    ((scan_eq joint book).symm.trans done)

end SolveChess.Reflect.Split.Develop.OpeningReplay
