import SolveChess.Reflect.Cover
import SolveChess.Reflect.QueenSound

/-! # Two transpositions, both losing

The queen and bishop attacks can arrive in either order. Black can
merge their destinations in two ways. The queen mates against both.
-/

namespace SolveChess.Reflect.Split.Develop.Cover.Overlap

open Bounds Frozen Horizon OpeningCertificate Square

def first : Move := ⟨e2,e3,none⟩
def bishop : Move := ⟨d3,g6,none⟩
def queen : Move := ⟨d1,f3,none⟩
def a : List Move := [⟨f1,d3,none⟩, ⟨f8,b4,none⟩, queen, ⟨b8,c6,none⟩]
def b : List Move := [⟨f1,d3,none⟩, ⟨f8,b4,none⟩, bishop, ⟨d8,h4,none⟩]
def capture : Move := ⟨f3,f7,none⟩
def attack : List Move := [capture, ⟨f7,e8,none⟩]

def path (ds : List Move) := directLine 4 first ds
def mirror (ds : List Move) := splitLine 4 first ds
def entry (ds : List Move) : Entry :=
  let s := endOf (path ds)
  ⟨s.position, s.halfMoveClock⟩

def homes := Table.ofList [entry a, entry b]
def empty : Table := .ofList []
def attempts : List Batch :=
  [⟨2, [⟨0, bishop, [⟨d8,h4,none⟩, ⟨c6,b8,none⟩]⟩,
        ⟨1, queen, [⟨b8,c6,none⟩, ⟨h4,d8,none⟩]⟩]⟩]

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000

private theorem single (g : ReplyCover.Group) (ok : g.check = true) :
    ReplyCover.passes [g] {} = true := by
  simp [ReplyCover.passes, ok, List.all_eq_true]

theorem separate : test homes empty (avoids attack 3) attempts = true := by
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_, single _ ?_⟩
  · decide +kernel
  · decide +kernel

/-- This lower bound needs no assumption about material or the other
    rows chosen for the continuations. -/
theorem two {more : Table} {allow : Position → Bool} {hi : Upper}
    (ok : check homes empty more allow = true)
    (r : Respects hi) (valid : ∀ q, UpperOK noKeys .white hi q)
    (done : answers hi more = true) : 2 ≤ (addresses more).length :=
  required separate (by decide +kernel) ok r valid done

def short := [a ++ [bishop, ⟨c6,b8,none⟩], b ++ [queen, ⟨h4,d8,none⟩]]
def long := [a ++ [bishop, ⟨d8,h4,none⟩], b ++ [queen, ⟨b8,c6,none⟩]]

def verify (n : Nat) (ds : List Move) : Bool :=
  let e := entry ds
  pairOK 4 e first ds && e.bound == 6 && Counter.test .white attack n e.position

theorem shortOK : short.all (verify 1) = true := by decide +kernel
theorem longOK : long.all (verify 3) = true := by decide +kernel

theorem common :
    sameKey (positionKey (entry short[0]).position) (positionKey (entry short[1]).position) = true ∧
    sameKey (positionKey (entry long[0]).position) (positionKey (entry long[1]).position) = true := by
  constructor <;> decide +kernel

/-- The clock and earlier positions have been checked separately on
    all eight paths. Both winning players can be run directly. -/
theorem punish {ds : List Move} {n : Nat}
    (mem : ds ∈ short ∧ n = 1 ∨ ds ∈ long ∧ n = 3) :
    (ReachableState (endOf (path ds)) ∧
      ForcesBy .white (Counter.play .white attack n) (endOf (path ds)) n) ∧
    (ReachableState (endOf (mirror ds)) ∧
      ForcesBy .black (Counter.play .black (attack.map move) n) (endOf (mirror ds)) n) := by
  have ok : verify n ds = true := by
    rcases mem with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact List.all_eq_true.mp shortOK ds m
    · exact List.all_eq_true.mp longOK ds m
  have le : n ≤ 3 := by rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  obtain ⟨h, won⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨pair, clock⟩ := (Bool.and_eq_true _ _).mp h
  have early : (entry ds).bound + n < 100 := by
    have := eq_of_beq clock
    omega
  obtain ⟨reach, _, other, _⟩ := pair_wins pair (Counter.wins won early)
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at pair
  obtain ⟨⟨⟨⟨⟨⟨⟨_, sa⟩, ca⟩, ka⟩, _⟩, sb⟩, cb⟩, kb⟩ := pair
  have flip := Queen.reflected ((Counter.key kb).trans won)
  rw [pos_pos] at flip
  exact ⟨⟨reach, Counter.forces ((Counter.key ka).trans won) (ca.symm ▸ early) (count_lt sa)⟩,
    other, Counter.forces flip (cb.symm ▸ early) (count_lt sb)⟩

end SolveChess.Reflect.Split.Develop.Cover.Overlap
