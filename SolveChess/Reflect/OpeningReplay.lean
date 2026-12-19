import SolveChess.Reflect.GuardResult
import SolveChess.Frontier
import SolveChess.Replay

/-! # Checking opening continuations in batches

On a fixed book, a new defense may rescue a previously open pair.
Different defenses can choose different replies. A replayed batch
can depend on itself as well as the combined bounds. Each lookup
retains the exit's actual minimum clock.
-/

namespace SolveChess.Reflect.Split.Develop.OpeningReplay

open Bounds Frozen Replay

/-- Use White as the attacker in the orientation of the book. -/
structure Defense where
  bound : Upper
  respects : Respects bound
  valid : ∀ p, UpperOK noKeys .white bound p

def guards : Defense :=
  ⟨Finish.upper (Finish.collect Finish.Guard.plans),
   Finish.respects _, Finish.Guard.bound⟩

def fromLibrary (d : Forward.Defenses) : Defense :=
  ⟨d.bound .white, d.respects .white, d.valid .white⟩

def merge (a b : Defense) : Defense where
  bound p := min (a.bound p) (b.bound p)
  respects p q h := by simp only [a.respects p q h, b.respects p q h]
  valid := upperOK_min a.valid b.valid

/-- In generated proofs, split this test using Replay.Tree.all_node. -/
def passes (base : Defense) (tree : Tree) : Bool :=
  tree.all (Tree.upperEntry .white base.bound tree)

def extend (base : Defense) (tree : Tree) (ok : passes base tree = true) : Defense where
  bound := tree.upper base.bound
  respects := tree.upper_respects base.respects
  valid := Tree.upper_ok base.valid base.respects ok

theorem improves (base : Defense) (tree : Tree) (ok : passes base tree = true)
    (p : Position) : (extend base tree ok).bound p ≤ base.bound p := by
  change tree.upper base.bound p ≤ base.bound p
  rw [Tree.upper_eq]
  exact Nat.min_le_right _ _

def outstanding (base : Defense) (b : Book) : List Entry :=
  (Finish.remaining (Finish.collect Finish.Guard.plans) b.exits).filter
    fun e => decide (e.bound < base.bound e.position)

/-- For the same book, adding a checked batch can only remove obligations. -/
theorem shrinks (base : Defense) (tree : Tree) (ok : passes base tree = true)
    (b : Book) {e : Entry} (h : e ∈ outstanding (extend base tree ok) b) :
    e ∈ outstanding base b := by
  obtain ⟨mem, short⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨mem, decide_eq_true
    (Nat.lt_of_lt_of_le (of_decide_eq_true short) (improves base tree ok _))⟩

def solve (base : Defense) (b : Book) (checked : Develop.check b = true)
    (done : outstanding base b = []) : WeakSolution := by
  apply Finish.Guard.solve checked base.respects base.valid
  intro e mem
  apply Nat.le_of_not_lt
  intro short
  have still : e ∈ outstanding base b := List.mem_filter.mpr ⟨mem, decide_eq_true short⟩
  rw [done] at still
  cases still

/-- An exact index for the repeated membership tests when scanning a book. -/
def marked (keys : Std.HashSet Nat) (p : Position) : Bool :=
  if p.sideToMove = .white then keys.contains (code p)
  else (fastLegalMoves p).any fun d => keys.contains (code (applyMove p d))

theorem marked_eq (ps : List Position) :
    marked (.ofList (ps.map code)) = Finish.covered ps := by
  have same (p : Position) : (Std.HashSet.ofList (ps.map code)).contains (code p) =
      Finish.known ps p := by
    apply Bool.eq_iff_iff.mpr
    simp only [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList, List.contains_iff_mem,
      List.mem_map, Finish.known_iff]
    exact ⟨fun ⟨q, mem, eq⟩ => ⟨q, mem, keyCode_inj eq⟩,
      fun ⟨q, mem, eq⟩ => ⟨q, mem, congrArg keyCode eq⟩⟩
  funext p
  simp only [marked, Finish.covered, same]

def indexed (ps : List Position) (ok : Finish.Closed ps) : Defense :=
  let keys := Std.HashSet.ofList (ps.map code)
  { bound := fun p => if marked keys p then 0 else 150
    respects := by rw [marked_eq]; exact Finish.respects ps
    valid := by rw [marked_eq]; exact Finish.valid ok }

theorem indexed_eq (ps : List Position) (ok : Finish.Closed ps) :
    (indexed ps ok).bound = Finish.upper ps := by
  simp only [indexed, marked_eq]
  rfl

def fastGuards := indexed _ Finish.Guard.allClocks

def scan (base : Defense) (b : Book) : List Entry :=
  let keys := Std.HashSet.ofList ((Finish.collect Finish.Guard.plans).map code)
  (b.exits.entries.toList.filter fun e => !marked keys e.position).filter
    fun e => decide (e.bound < base.bound e.position)

theorem scan_eq (base : Defense) (b : Book) : scan base b = outstanding base b := by
  simp only [scan, marked_eq, outstanding, Finish.remaining]

theorem original (b : Book) : scan fastGuards b = outstanding guards b := by
  rw [scan_eq]
  simp only [outstanding, fastGuards, indexed_eq, guards]
  rfl

theorem merge_sub (a b : Defense) (book : Book) {e : Entry} (mem : e ∈ scan (merge a b) book) :
    e ∈ scan a book ∧ e ∈ scan b book := by
  simp only [scan, List.mem_filter, decide_eq_true_eq, merge] at mem ⊢
  exact ⟨⟨mem.1, Nat.lt_of_lt_of_le mem.2 (Nat.min_le_left _ _)⟩,
    ⟨mem.1, Nat.lt_of_lt_of_le mem.2 (Nat.min_le_right _ _)⟩⟩

end SolveChess.Reflect.Split.Develop.OpeningReplay
