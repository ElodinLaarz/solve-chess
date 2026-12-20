import SolveChess.Reflect.OpeningReplay
import SolveChess.Reflect.AlternateData

/-! # Combining the defenses obtained from different opening searches

The earlier book and the alternate book share exits. Their checked
trees can be used independently of how each book reached those exits.
An additional exit has a single legal escape. We verify the answer
first, then check that the exit can use that answer.
-/

namespace SolveChess.Reflect.Split.Develop.OpeningReplay

open Bounds Frozen Replay Square Horizon

def alternate : Defense := indexed _ (Finish.closed Finish.Alternate.passed)
def shared : Defense := merge fastGuards alternate

theorem alternateWins {x : Finish.Case} (mem : x ∈ Finish.Alternate.plans) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black x.black (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white x.white (endOf x.split) (2*x.depth)) :=
  Finish.both (List.all_eq_true.mp Finish.Alternate.passed x mem)

def lastExit : Finish.Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩,
    ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1, [⟨f4,d4,none⟩],
    .fork [(⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000

theorem lastOK : lastExit.check = true := by decide +kernel

theorem lastWins :
    (ReachableState (endOf lastExit.direct) ∧
      ForcesBy .black lastExit.black (endOf lastExit.direct) 2) ∧
    (ReachableState (endOf lastExit.split) ∧
      ForcesBy .white lastExit.white (endOf lastExit.split) 2) :=
  Finish.both lastOK

def empty : Defense := ⟨noRule, noRule_respects, noRule_ok .white⟩

def answer : Tree :=
  let p := applyMove lastExit.position ⟨e3,d3,none⟩
  let q := applyMove p ⟨f4,d4,none⟩
  let x := code p
  let y := code q
  .node (.node .leaf (min x y) 0 .leaf) (max x y) 0 .leaf

def entry : Tree := .node .leaf (code lastExit.position) 0 .leaf

theorem tailOK : passes empty answer = true := by decide +kernel

/-- A zero bound avoids reducing the other library during kernel replay. -/
def prefer (a b : Defense) : Defense where
  bound p := if a.bound p = 0 then 0 else min (a.bound p) (b.bound p)
  respects p q eq := by simp only [a.respects p q eq, b.respects p q eq]
  valid := by
    have eq : (fun p => if a.bound p = 0 then 0 else min (a.bound p) (b.bound p)) =
        (merge a b).bound := by
      funext p
      simp only [merge]
      split <;> omega
    rw [eq]
    exact (merge a b).valid

def withAnswer (base : Defense) := prefer (extend empty answer tailOK) base

theorem entryOK (base : Defense) : passes (withAnswer base) entry = true := by rfl

def combined (base : Defense) := extend (withAnswer base) entry (entryOK base)

theorem rescued (base : Defense) : (combined base).bound lastExit.position = 0 := by rfl

/-- A complete checked scan would give the opening players. -/
def finishBook (book : Book) (checked : Develop.check book = true)
    (done : scan (combined shared) book = []) : WeakSolution :=
  solve (combined shared) book checked ((scan_eq _ _).symm.trans done)

end SolveChess.Reflect.Split.Develop.OpeningReplay
