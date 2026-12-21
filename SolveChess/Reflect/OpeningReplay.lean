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
  bound := preferZero a.bound b.bound
  respects p q h := by simp only [preferZero_eq, a.respects p q h, b.respects p q h]
  valid := by rw [preferZero_eq]; exact upperOK_min a.valid b.valid

theorem merge_left (a b : Defense) (p : Position) : (merge a b).bound p ≤ a.bound p := by
  simp only [merge, preferZero_eq]
  exact Nat.min_le_left _ _

theorem merge_right (a b : Defense) (p : Position) : (merge a b).bound p ≤ b.bound p := by
  simp only [merge, preferZero_eq]
  exact Nat.min_le_right _ _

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

/-- Give the player only its executable bound. The equality ties it to
    the checked library without putting a proof in the strategy. -/
def solveWith (hi : Upper) (base : Defense) (same : base.bound = hi) (b : Book) (checked : Develop.check b = true)
    (done : outstanding base b = []) : WeakSolution := by
  apply Finish.Guard.solve (hi := hi) checked (same ▸ base.respects) (same ▸ base.valid)
  rw [← same]
  intro e mem
  apply Nat.le_of_not_lt
  intro short
  have still : e ∈ outstanding base b := List.mem_filter.mpr ⟨mem, decide_eq_true short⟩
  rw [done] at still
  cases still

def solve (base : Defense) := solveWith base.bound base rfl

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

def indexKeys (ps : List Position) := Std.HashSet.ofList (ps.map code)

/-- Supply the finished index as data. Constructing it inside a function
    returning Upper lets the compiler repeat the work on each lookup. -/
def indexBound (keys : Std.HashSet Nat) : Upper :=
  fun p => if marked keys p then 0 else 150

theorem indexBound_eq (ps : List Position) : indexBound (indexKeys ps) = Finish.upper ps := by
  unfold indexBound indexKeys
  rw [marked_eq]
  rfl

def indexed (ps : List Position) (ok : Finish.Closed ps) : Defense where
  bound := indexBound (indexKeys ps)
  respects := by rw [indexBound_eq]; exact Finish.respects ps
  valid := by rw [indexBound_eq]; exact Finish.valid ok

theorem indexed_eq (ps : List Position) (ok : Finish.Closed ps) :
    (indexed ps ok).bound = Finish.upper ps :=
  indexBound_eq ps

def fastGuards := indexed _ Finish.Guard.allClocks

/-- Guard.solve supplies the fixed guards independently of the additional
    library. Share the same index across books and scans. -/
def guardKeys := indexKeys (Finish.collect Finish.Guard.plans)

def scanBound (hi : Upper) (b : Book) : List Entry :=
  (b.exits.entries.toList.filter fun e => !marked guardKeys e.position).filter
    fun e => decide (e.bound < hi e.position)

def scan (base : Defense) (b : Book) := scanBound base.bound b

theorem scan_eq (base : Defense) (b : Book) : scan base b = outstanding base b := by
  simp only [scan, scanBound, guardKeys, indexKeys, marked_eq, outstanding, Finish.remaining]

theorem original (b : Book) : scan fastGuards b = outstanding guards b := by
  rw [scan_eq]
  simp only [outstanding, fastGuards, indexed_eq, guards]
  rfl

theorem merge_sub (a b : Defense) (book : Book) {e : Entry} (mem : e ∈ scan (merge a b) book) :
    e ∈ scan a book ∧ e ∈ scan b book := by
  simp only [scan, scanBound, List.mem_filter, decide_eq_true_eq, merge, preferZero_eq] at mem ⊢
  exact ⟨⟨mem.1, Nat.lt_of_lt_of_le mem.2 (Nat.min_le_left _ _)⟩,
    ⟨mem.1, Nat.lt_of_lt_of_le mem.2 (Nat.min_le_right _ _)⟩⟩

end SolveChess.Reflect.Split.Develop.OpeningReplay
