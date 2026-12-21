import SolveChess.ReplyCover
import SolveChess.Reflect.Develop
import SolveChess.Replay

/-! # What can changing just the last replies achieve?

Keep the internal rows and a table of already certified exits fixed.
A proposed book may answer each attack by any legal move. Each reply
must return to the fixed tables or use a permitted new key at a clock
no earlier than the clock recorded for it.
-/

namespace SolveChess.Reflect.Split.Develop.Cover

open Horizon Frozen Bounds Replay ReplyCover

variable {home known more : Table} {allow : Position → Bool} {p : Position}
  {k : Nat} {keys : List Nat} {hi : Upper}

def free (home known : Table) (q : Position) (clock : Nat) : Bool :=
  Replies.listed home q clock || Replies.listed known q clock

def check (home known more : Table) (allow : Position → Bool) : Bool :=
  home.entries.toList.all fun e =>
    (fastLegalMoves e.position).all fun a =>
      let p := applyMove e.position a
      let k := tick e.position e.bound a
      (fastLegalMoves p).any fun d =>
        let q := applyMove p d
        let j := tick p k d
        free home known q j || (Replies.listed more q j && allow q)

private theorem reply {e : Entry} {a : Move}
    (ok : check home known more allow = true) (mem : e ∈ home.entries)
    (legal : IsLegalMove e.position a) :
    let p := applyMove e.position a
    let k := tick e.position e.bound a
    ∃ d, IsLegalMove p d ∧
      let q := applyMove p d
      let j := tick p k d
      free home known q j = true ∨ Replies.listed more q j = true ∧ allow q = true := by
  have row := List.all_eq_true.mp ok e (Array.mem_toList_iff.mpr mem)
  have found := List.all_eq_true.mp row a ((mem_fastLegalMoves_iff _ _).mpr legal)
  simpa only [List.any_eq_true, mem_fastLegalMoves_iff, Bool.or_eq_true,
    Bool.and_eq_true] using found

private theorem payable {t : Table} (done : answers hi t = true)
    (r : Respects hi) (found : Replies.listed t p k = true) : hi p ≤ k := by
  obtain ⟨_, hit, le⟩ := Replies.listed_iff.mp found
  obtain ⟨e, mem, eq, same⟩ := Table.find?_mem hit
  have paid := of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr mem))
  rw [r _ _ eq, same] at paid
  exact Nat.le_trans paid le

/-- The filter on new keys only restricts the search. It never takes
    the place of a full-game bound on an exit. -/
def solve {file : Fin 8} (start : roots file home = true)
    (ok : check home known more allow = true)
    (r : Respects hi) (valid : ∀ q, UpperOK noKeys .white hi q)
    (prior : answers hi known = true) (done : answers hi more = true) : WeakSolution := by
  refine Split.finish (Replies.respects _ _ r) (Replies.valid_of_replies r valid ?_)
    (roots_covered _ start)
  intro e mem _ a legal
  obtain ⟨d, leg, path⟩ := reply ok mem legal
  refine ⟨⟨_, leg⟩, Replies.needed_le.mpr (.inr ⟨d, leg, Replies.cost_le ?_⟩)⟩
  rcases path with old | ⟨hit, _⟩
  · rcases (Bool.or_eq_true _ _).mp old with back | hit
    · obtain ⟨_, found, le⟩ := Replies.listed_iff.mp back
      refine Nat.le_trans (Nat.min_le_left _ _) ?_
      simpa only [Table.upper, found, Option.getD_some] using le
    exact Nat.le_trans (Nat.min_le_right _ _) (payable prior r hit)
  exact Nat.le_trans (Nat.min_le_right _ _) (payable done r hit)

structure Attack where
  index : Nat
  move : Move
  exclude : List Move

structure Batch where
  cost : Nat
  attacks : List Attack

/-- The generator can ask to omit a destination. We keep it unless
    the filter also rejects it. Extra keys weaken the lower bound. -/
def options (w : Attack) (allow : Position → Bool) (p : Position) : List Nat :=
  (fastLegalMoves p).filterMap fun d =>
    let q := applyMove p d
    if !w.exclude.contains d || allow q then some (code q) else none

def source (home : Table) (w : Attack) : Entry :=
  home.entries[w.index]?.getD ⟨initialPosition, 0⟩

def needed (home known : Table) (w : Attack) : Bool :=
  let e := source home w
  let p := applyMove e.position w.move
  let k := tick e.position e.bound w.move
  decide (w.index < home.entries.size) && (fastLegalMoves e.position).contains w.move &&
    (fastLegalMoves p).all fun d => !free home known (applyMove p d) (tick p k d)

def row (home : Table) (allow : Position → Bool) (w : Attack) : List Nat :=
  options w allow (applyMove (source home w).position w.move)

def group (home : Table) (allow : Position → Bool) (b : Batch) : Group :=
  ⟨b.cost, b.attacks.map (row home allow)⟩

def test (home known : Table) (allow : Position → Bool) (bs : List Batch) : Bool :=
  (bs.all fun b => b.attacks.all (needed home known)) &&
  passes (bs.map (group home allow)) {}

def price (bs : List Batch) := (bs.map Batch.cost).sum

/-- Counting different position keys also lower bounds the number
    of table entries even if a proposed table has duplicate rows. -/
def addresses (t : Table) := (t.entries.toList.map fun e => code e.position).eraseDups

theorem minimum {bs : List Batch}
    (pass : test home known allow bs = true) (ok : check home known more allow = true) :
    price bs ≤ (addresses more).length := by
  obtain ⟨all, disjoint⟩ := (Bool.and_eq_true _ _).mp pass
  have enough : ∀ g ∈ bs.map (group home allow), Hits (addresses more) g.rows := by
    intro g member
    obtain ⟨b, mem, rfl⟩ := List.mem_map.mp member
    intro xs inside
    obtain ⟨w, used, rfl⟩ := List.mem_map.mp inside
    have valid := List.all_eq_true.mp (List.all_eq_true.mp all b mem) w used
    simp only [needed, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      mem_fastLegalMoves_iff, List.all_eq_true] at valid
    obtain ⟨⟨index, leg⟩, no⟩ := valid
    have earlier : source home w ∈ home.entries := by
      simp [source, index]
    obtain ⟨d, legal, path⟩ := reply ok earlier leg
    obtain ⟨hit, permitted⟩ := path.resolve_left (by
      have h := no d legal
      simpa only [Bool.not_eq_true', ← Bool.not_eq_true] using h)
    obtain ⟨_, found, _⟩ := Replies.listed_iff.mp hit
    obtain ⟨e, he, eq, _⟩ := Table.find?_mem found
    refine ⟨code e.position, List.mem_filterMap.mpr ⟨d, (mem_fastLegalMoves_iff _ _).mpr legal, ?_⟩, ?_⟩
    · simp only [permitted, Bool.or_true, ↓reduceIte, code, eq]
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr he, rfl⟩)
  have le := ReplyCover.lower disjoint enough
  have count : total (bs.map (group home allow)) = price bs := by
    simp only [total, price, List.map_map]
    rfl
  rw [count] at le
  exact Nat.le_trans le (List.length_filter_le _ _)

/-- A successful full-game bound cannot leave an immediate mate
    available before the automatic draw. -/
def tactical (p : Position) : Bool :=
  (fastLegalMoves p).all fun m => !mateB .white (applyMove p m)

theorem safe (valid : UpperOK noKeys .white hi p) (small : hi p < 150) :
    tactical p = true := by
  apply List.all_eq_true.mpr
  intro m mem
  have leg := (mem_fastLegalMoves_iff _ _).mp mem
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, mateB_iff]
  intro won
  have turn : p.sideToMove = .white := by simpa [applyMove] using won.2
  rcases valid with far | other | stuck | bare | moves
  · exact (Nat.not_le.mpr small) far
  · exact other.1 turn
  · exact stuck ⟨m, leg⟩
  · exact bare.dead ⟨_, .step m leg (.refl _), won.1⟩
  rw [if_pos turn] at moves
  exact (moves m leg).2 won

def early (home : Table) : Bool :=
  home.entries.toList.all fun e => decide (e.bound < 148)

/-- A full-game solution can be tested against any independently
    checked restriction on the new replies. -/
private theorem restrict {bs : List Batch} {limit : Nat} {filter : Position → Bool}
    (pass : test home known filter bs = true)
    (small : home.entries.toList.all (fun e => decide (e.bound + 2 < limit)) = true)
    (ok : check home known more allow = true)
    (r : Respects hi) (done : answers hi more = true)
    (must : ∀ q, hi q < limit → filter q = true) :
    price bs ≤ (addresses more).length := by
  apply minimum pass
  apply List.all_eq_true.mpr
  intro e mem
  have clock := of_decide_eq_true (List.all_eq_true.mp small e mem)
  apply List.all_eq_true.mpr
  intro a leg
  obtain ⟨d, legal, path⟩ := reply ok (Array.mem_toList_iff.mp mem)
    ((mem_fastLegalMoves_iff _ _).mp leg)
  refine List.any_eq_true.mpr ⟨d, (mem_fastLegalMoves_iff _ _).mpr legal,
    (Bool.or_eq_true _ _).mpr ?_⟩
  rcases path with old | ⟨hit, _⟩
  · exact .inl old
  refine .inr ((Bool.and_eq_true _ _).mpr ⟨hit, must _ ?_⟩)
  apply Nat.lt_of_le_of_lt (payable done r hit)
  unfold tick
  split
  · omega
  split <;> omega

/-- No material heuristic or restriction on the chosen replies is
    required. A successful table must also pass the tactical filter. -/
theorem necessary {bs : List Batch} (pass : test home known tactical bs = true)
    (small : early home = true) (ok : check home known more allow = true)
    (r : Respects hi) (valid : ∀ q, UpperOK noKeys .white hi q)
    (done : answers hi more = true) : price bs ≤ (addresses more).length := by
  apply restrict (limit := 150) pass _ ok r done (fun q => safe (valid q))
  apply List.all_eq_true.mpr
  intro e mem
  have := of_decide_eq_true (List.all_eq_true.mp small e mem)
  exact decide_eq_true (by omega)

/-- Also reject forced mates witnessed by the supplied attacking moves.
    The search checks every legal defense, including quiet moves. -/
def avoids (moves : List Move) (n : Nat) (p : Position) : Bool :=
  tactical p && (p.sideToMove != .white || !Counter.test .white moves n p)

def timeLeft (home : Table) (n : Nat) : Bool :=
  home.entries.toList.all fun e => decide (e.bound + 2 < 100 - n)

/-- A short tactical refutation rules out a reply for every full-game
    upper bound. The clock margin includes the two moves into the exit. -/
theorem required {bs : List Batch} {moves : List Move} {n : Nat}
    (pass : test home known (avoids moves n) bs = true)
    (small : timeLeft home n = true) (ok : check home known more allow = true)
    (r : Respects hi) (valid : ∀ q, UpperOK noKeys .white hi q)
    (done : answers hi more = true) : price bs ≤ (addresses more).length := by
  apply restrict (limit := 100 - n) pass small ok r done
  intro q low
  refine (Bool.and_eq_true _ _).mpr ⟨safe (valid q) (by omega), ?_⟩
  by_cases side : q.sideToMove = .white
  · have nm : ¬ Mate .white q := by
      intro win
      have := win.2
      simp [side, Color.opponent] at this
    have no := upper_sound noKeys .white valid (Nat.le_refl (hi q)) nm
    apply (Bool.or_eq_true _ _).mpr
    right
    simp only [Bool.not_eq_true', ← Bool.not_eq_true]
    intro win
    have := Counter.wins (k := hi q) win (by omega)
    exact Bool.false_ne_true (no.symm.trans this)
  · simp [side]

end SolveChess.Reflect.Split.Develop.Cover
