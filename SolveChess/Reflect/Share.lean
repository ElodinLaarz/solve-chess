import SolveChess.Reflect.OpeningReplay
import SolveChess.Reflect.Paired

/-! # Sharing the position after an attack

An exit asks for a full-game defense against every legal attack. If
one of these attacks is also possible from a second row, a defense
for the exit can supply the missing reply at the second row. We check
the legal move, the resulting key and both clocks. Only an exit whose
bound must be supplied independently may justify such a lookup.
-/

namespace SolveChess.Reflect.Split.Develop.Share

open Bounds Frozen Horizon OpeningReplay

abbrev Index := Position → Option (Nat × Move)

variable {home exits : Table} {index : Index} {e : Entry} {p : Position}
  {k : Nat} {hi : Upper} {m : Move}

/-- The predecessor must have a real move in a non-bare game.
    Stay below the threshold for a draw claim by intended move
    on both turns, so the bound must give an actual reply. -/
def via (e : Entry) (m : Move) (p : Position) (k : Nat) : Bool :=
  e.position.sideToMove == .white && decide (e.bound < 99) &&
  okMove e.position m && !decide (OnlyNonAdjacentKings e.position.board) &&
  sameKey (positionKey (applyMove e.position m)) (positionKey p) &&
  decide (tick e.position e.bound m ≤ k) && decide (k < 99) &&
  !decide (OnlyNonAdjacentKings p.board) && !(fastLegalMoves p).isEmpty

def shared (exits : Table) (index : Index) (p : Position) (k : Nat) : Bool :=
  match index p with
  | none => false
  | some (i,m) => exits.entries[i]?.any fun e => via e m p k

def supports (home exits : Table) (index : Index) (p : Position) (k : Nat) : Bool :=
  Replies.reply home exits p k || shared exits index p k ||
    (fastLegalMoves p).any fun d => Replay.mateB .black (applyMove p d)

def check (home exits : Table) (index : Index) : Bool :=
  home.entries.toList.all fun e =>
    home.shows e && e.position.sideToMove == .white &&
    (fastLegalMoves e.position).all fun a =>
      supports home exits index (applyMove e.position a) (tick e.position e.bound a)

private theorem follow (low : hi p ≤ k) (early : k < 99)
    (stops : Stops noKeys .white hi p m) :
    hi (applyMove p m) ≤ tick p k m := by
  have h := stops.1.resolve_left (by simp [noKeys])
  unfold tick
  split <;> rename_i reset
  · rw [if_pos reset] at h
    exact Nat.le_of_eq h
  rw [if_neg reset] at h
  omega

private theorem share (valid : ∀ q, UpperOK noKeys .white hi q)
    (r : Respects hi) (low : hi e.position ≤ e.bound) (ok : via e m p k = true) :
    hi p ≤ k ∧ ∃ d, IsLegalMove p d ∧ hi (applyMove p d) ≤ tick p k d := by
  simp only [via, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, sameKey_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨side, early⟩, can⟩, full⟩, eq⟩, clock⟩, soon⟩, pieces⟩, has⟩ := ok
  have leg := Contact.legal_ok can
  have le : hi p ≤ k := by
    rw [← r _ _ eq]
    rcases valid e.position with big | late | stuck | bare | moves
    · omega
    · exact (late.1 side).elim
    · exact (stuck ⟨_, leg⟩).elim
    · contradiction
    rw [if_pos side] at moves
    exact Nat.le_trans (follow low early (moves _ leg)) clock
  refine ⟨le, ?_⟩
  have other : p.sideToMove ≠ .white := by
    rw [← show (applyMove e.position m).sideToMove = p.sideToMove from
      congrArg PositionKey.sideToMove eq]
    simp [applyMove, side, Color.opponent]
  rcases valid p with big | late | stuck | bare | moves
  · omega
  · have := late.2
    omega
  · cases h : fastLegalMoves p with
    | nil => contradiction
    | cons d ds => exact (stuck ⟨d, (mem_fastLegalMoves_iff _ _).mp (by simp [h])⟩).elim
  · contradiction
  rw [if_neg other] at moves
  obtain ⟨d, reply, stop⟩ := moves
  exact ⟨d, reply, follow le soon stop⟩

theorem inherited (valid : ∀ q, UpperOK noKeys .white hi q)
    (r : Respects hi) (done : answers hi exits = true)
    (ok : shared exits index p k = true) :
    hi p ≤ k ∧ ∃ d, IsLegalMove p d ∧ hi (applyMove p d) ≤ tick p k d := by
  unfold shared at ok
  split at ok
  · contradiction
  simp only [Option.any_eq_true] at ok
  obtain ⟨e, mem, yes⟩ := ok
  exact share valid r (of_decide_eq_true (List.all_eq_true.mp done e
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? mem)))) yes

private theorem paid (r : Respects hi) (done : answers hi exits = true)
    (hit : Replies.listed exits p k = true) : hi p ≤ k := by
  obtain ⟨n, found, le⟩ := Replies.listed_iff.mp hit
  obtain ⟨e, mem, eq, bound⟩ := Table.find?_mem found
  rw [← r _ _ eq]
  exact Nat.le_trans
    (of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr mem)))
    (bound ▸ le)

private theorem response (valid : ∀ q, UpperOK noKeys .white hi q)
    (r : Respects hi) (done : answers hi exits = true)
    (ok : supports home exits index p k = true) :
    ∃ d, IsLegalMove p d ∧ home.upperWith (base hi) (applyMove p d) ≤ tick p k d := by
  have enough (d : Move) (leg : IsLegalMove p d) (low : hi (applyMove p d) ≤ tick p k d) :
      ∃ d, IsLegalMove p d ∧ home.upperWith (base hi) (applyMove p d) ≤ tick p k d :=
    ⟨d, leg, Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) low)⟩
  simp only [supports, Bool.or_eq_true] at ok
  rcases ok with (direct | use) | win
  · obtain ⟨d, h, choices⟩ := List.any_eq_true.mp direct
    have leg := (mem_fastLegalMoves_iff _ _).mp h
    rcases (Bool.or_eq_true _ _).mp choices with back | exit
    · obtain ⟨_, found, le⟩ := Replies.listed_iff.mp back
      refine ⟨d, leg, Nat.le_trans (Nat.min_le_left _ _) ?_⟩
      simpa [Table.upper, found] using le
    exact enough d leg (paid r done exit)
  · obtain ⟨d, leg, low⟩ := (inherited valid r done use).2
    exact enough d leg low
  obtain ⟨d, h, won⟩ := List.any_eq_true.mp win
  have mat : Counter.test .black [] 0 (applyMove p d) = true :=
    Counter.zero.mpr (Replay.mateB_iff.mp won)
  exact ⟨d, (mem_fastLegalMoves_iff _ _).mp h,
    by simp [Table.upperWith, base, Counter.bound, mat]⟩

def bound (home : Table) (hi : Upper) : Upper := Replies.extend .white home (base hi)

def extend (d : Defense) (checked : check home exits index = true)
    (done : answers d.bound exits = true) : Defense where
  bound := bound home d.bound
  respects := Replies.respects _ _ (base_key d.respects)
  valid := by
    refine Replies.valid_of_replies (base_key d.respects)
      (upperOK_min (Counter.valid .black [] 0) d.valid) ?_
    intro e mem _ a leg
    have row := (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp checked e (Array.mem_toList_iff.mpr mem))
    obtain ⟨m, legal, le⟩ := response d.valid d.respects done
      (List.all_eq_true.mp row.2 a ((mem_fastLegalMoves_iff _ _).mpr leg))
    exact ⟨⟨_, legal⟩, Replies.needed_le.mpr (.inr ⟨m, legal, Replies.cost_le le⟩)⟩

def solve {f : Fin 8} (start : roots f home = true) (checked : check home exits index = true)
    (d : Defense) (done : answers d.bound exits = true) : WeakSolution :=
  Split.finish (hi := bound home d.bound) (extend d checked done).respects (extend d checked done).valid
    (roots_covered (base d.bound) start)

/-- The fixed-book test keeps the original clock obligation on every
    row. A different cover may instead bypass some of the old exits. -/
def preserves (prior home exits : Table) : Bool :=
  prior.entries.toList.all fun x => x.position.sideToMove == .white &&
    (Replies.listed home x.position x.bound || Replies.listed exits x.position x.bound)

theorem restore {prior : Table} (same : preserves prior home exits = true)
    (checked : check home exits index = true) (d : Defense) (done : answers d.bound exits = true) :
    answers (extend d checked done).bound prior = true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨turn, hit⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp same x mem)
  apply decide_eq_true
  change Replies.extend .white home (base d.bound) x.position ≤ x.bound
  rw [Replies.extend, if_pos (eq_of_beq turn)]
  rcases (Bool.or_eq_true _ _).mp hit with localRow | remote
  · obtain ⟨n, found, le⟩ := Replies.listed_iff.mp localRow
    apply Nat.le_trans (Nat.min_le_left _ _)
    simpa [Table.upper, found] using le
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _)
    (paid d.respects done remote))

/-- These are the only remaining full-game requests. -/
def pending (prior : Defense) (exits : Table) : List Entry :=
  exits.entries.toList.filter fun x => decide (x.bound < prior.bound x.position)

theorem complete (prior d : Defense)
    (done : ∀ x ∈ pending prior exits, d.bound x.position ≤ x.bound) :
    answers (merge prior d).bound exits = true := by
  apply List.all_eq_true.mpr
  intro x mem
  apply decide_eq_true
  by_cases hit : prior.bound x.position ≤ x.bound
  · exact Nat.le_trans (merge_left prior d _) hit
  exact Nat.le_trans (merge_right prior d _)
    (done x (List.mem_filter.mpr ⟨mem, decide_eq_true (Nat.lt_of_not_ge hit)⟩))

def finish {f : Fin 8} (start : roots f home = true) (checked : check home exits index = true)
    (prior d : Defense) (done : ∀ x ∈ pending prior exits, d.bound x.position ≤ x.bound) :
    WeakSolution :=
  let v := extend (merge prior d) checked (complete prior d done)
  Split.finish (hi := bound home (preferZero prior.bound d.bound)) v.respects v.valid
    (roots_covered _ start)

/-- A decisive opening requires a win for the attacker in *both*
    histories of at least one retained pair. -/
theorem decisive {f : Fin 8} (start : roots f home = true) (checked : check home exits index = true)
    (prior : Defense) (paired : ∀ x ∈ pending prior exits, ∃ a ms, pairOK f x a ms = true)
    (out : ¬ HasValue initialState .draw) :
    ∃ x ∈ pending prior exits, ∃ a ms, pairOK f x a ms = true ∧
      ReachableState (endOf (directLine f a ms)) ∧
      HasValue (endOf (directLine f a ms)) .whiteWins ∧
      ReachableState (endOf (splitLine f a ms)) ∧
      HasValue (endOf (splitLine f a ms)) .blackWins := by
  apply Classical.byContradiction
  intro no
  apply out
  let exactBound : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
  refine (finish start checked prior exactBound ?_).hasValue
  intro x mem
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨a, ms, paths⟩ := paired x mem
  have early := Nat.lt_of_lt_of_le lt (cutoff_le .white x.position)
  exact no ⟨x, mem, a, ms, paths, pair_wins paths ((cutoff_iff early).mpr lt)⟩

end SolveChess.Reflect.Split.Develop.Share
