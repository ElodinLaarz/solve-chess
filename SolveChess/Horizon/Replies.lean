import SolveChess.Horizon.Cuts

/-! # Checking only the attacker's turns

Store clocks at which the defender can hold. For each attack from a
stored position, look for a reply leading back into the table or into
a second set of positions to prove separately. The reply can use a
different branch of the opening. At play time a one-ply minimization
recovers the missing entries for the defender's turns.
-/

namespace SolveChess.Horizon.Replies

open Bounds Frozen

variable {c : Color} {p : Position} {k : Nat} {m : Move}
  {home exits : Table} {hi : Upper}

/-- Clock needed before playing a particular reply. At 100 a claim
    is possible already. A quiet move can be declared at 99. -/
def cost (next : Upper) (p : Position) (m : Move) : Nat :=
  let k := next (applyMove p m)
  if resetsHalfMoveClock p m then (if k = 0 then 0 else 100)
  else min 99 (k - 1)

theorem cost_le (le : hi (applyMove p m) ≤ tick p k m) : cost hi p m ≤ k := by
  unfold tick at le
  simp only [cost]
  split at le <;> rename_i reset
  · simp [reset, Nat.eq_zero_of_le_zero le]
  rw [if_neg reset]
  omega

def best (next : Upper) (p : Position) : List Move → Nat
  | [] => 100
  | d :: ds => min (cost next p d) (best next p ds)

def needed (next : Upper) (p : Position) := best next p (fastLegalMoves p)

theorem needed_le {next : Upper} :
    needed next p ≤ k ↔ 100 ≤ k ∨ ∃ d, IsLegalMove p d ∧ cost next p d ≤ k := by
  simp only [← mem_fastLegalMoves_iff, needed]
  induction fastLegalMoves p with
  | nil => simp [best]
  | cons a as ih =>
    have le (a b : Nat) : min a b ≤ k ↔ a ≤ k ∨ b ≤ k := by omega
    simp only [best, le, ih, List.mem_cons]
    grind

theorem needed_key (next : Upper) : Respects (needed next) := by
  intro p q eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  have same (k : Nat) : needed next p ≤ k ↔ needed next q ≤ k := by
    simp only [needed_le, cost, reset_eq, isPawnMove, board,
      isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

def extend (c : Color) (home : Table) (hi : Upper) : Upper := fun p =>
  if p.sideToMove = c then home.upperWith hi p
  else min (needed (home.upperWith hi) p) (hi p)

/-- Skip the one-ply scan when the prior defense covers every clock. -/
def priorFirst (c : Color) (home : Table) (hi : Upper) : Upper := fun p =>
  if p.sideToMove = c then home.upperWith hi p
  else preferZero hi (needed (home.upperWith hi)) p

@[csimp] theorem extend_eq_priorFirst : extend = priorFirst := by
  funext c home hi p
  simp only [extend, priorFirst, preferZero_eq, Nat.min_comm (hi p)]

theorem respects (c : Color) (home : Table) (r : Respects hi) :
    Respects (extend c home hi) := by
  intro p q eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [extend, side, Table.upperWith_respects r p q eq, needed_key _ p q eq, r p q eq]

private theorem defender (side : p.sideToMove ≠ c) (ok : ∀ q, UpperOK noKeys c hi q) :
    UpperOK noKeys c (extend c home hi) p := by
  by_cases base : hi p ≤ needed (home.upperWith hi) p
  · apply upperOK_mono (hi := hi) _ _ (ok p)
    · simp [extend, side, Nat.min_eq_right base]
    · intro q
      unfold extend Table.upperWith
      split <;> exact Nat.min_le_right _ _
  have same : extend c home hi p = needed (home.upperWith hi) p := by
    simp [extend, side, Nat.min_eq_left (Nat.le_of_not_ge base)]
  by_cases late : 100 ≤ extend c home hi p
  · exact .inr (.inl ⟨side, late⟩)
  obtain ⟨d, leg, good⟩ := (needed_le.mp (Nat.le_of_eq same.symm)).resolve_left late
  have turn : (applyMove p d).sideToMove = c := by
    simp [applyMove, opponent side]
  refine .inr (.inr (.inr (.inr ?_)))
  rw [if_neg side]
  refine ⟨d, leg, .inr ?_, fun mate => ?_⟩
  · rw [show extend c home hi (applyMove p d) = home.upperWith hi (applyMove p d)
      by simp [extend, turn]]
    simp only [cost] at good
    split <;> rename_i reset
    · rw [if_pos reset] at good
      split at good <;> omega
    rw [if_neg reset] at good
    omega
  · have := mate.2
    simp [turn] at this

/-- A lookup in either list is enough, including a lookup on a
    different opening line. Both lists may have arbitrary indexes. -/
def listed (t : Table) (p : Position) (k : Nat) : Bool :=
  (t.find? p).any fun n => decide (n ≤ k)

theorem listed_iff {t : Table} :
    listed t p k = true ↔ ∃ n, t.find? p = some n ∧ n ≤ k := by
  simp only [listed, Option.any_eq_true, decide_eq_true_eq]

def reply (home exits : Table) (p : Position) (k : Nat) : Bool :=
  (fastLegalMoves p).any fun d =>
    let q := applyMove p d
    let j := tick p k d
    listed home q j || listed exits q j

def check (c : Color) (home exits : Table) : Bool :=
  home.entries.toList.all fun e =>
    home.shows e && e.position.sideToMove == c &&
    (fastLegalMoves e.position).all fun a =>
      reply home exits (applyMove e.position a) (tick e.position e.bound a)

private theorem reply_ok (r : Respects hi) (done : answers hi exits = true)
    (pass : reply home exits p k = true) :
    HasLegalMove p ∧ needed (home.upperWith hi) p ≤ k := by
  obtain ⟨d, mem, either⟩ := List.any_eq_true.mp pass
  have leg := (mem_fastLegalMoves_iff _ _).mp mem
  have le : home.upperWith hi (applyMove p d) ≤ tick p k d := by
    rcases (Bool.or_eq_true _ _).mp either with good | good
    · obtain ⟨_, found, le⟩ := listed_iff.mp good
      apply Nat.le_trans (Nat.min_le_left _ _)
      simp only [Table.upper, found, Option.getD_some]
      exact le
    obtain ⟨_, found, le⟩ := listed_iff.mp good
    obtain ⟨e, he, key, same⟩ := Table.find?_mem found
    have bound := of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr he))
    rw [r _ _ key, same] at bound
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans bound le)
  exact ⟨⟨_, leg⟩, needed_le.mpr (.inr ⟨d, leg, cost_le le⟩)⟩

/-- All positions in the extended table have certified upper bounds.
    An attack has to be answered at the clock stored for its starting
    point. Any later occurrence of the same key has at least that clock
    or must get its justification elsewhere. -/
theorem valid_of_replies (r : Respects hi) (ok : ∀ q, UpperOK noKeys c hi q)
    (support : ∀ e ∈ home.entries, e.position.sideToMove = c →
      ∀ a, IsLegalMove e.position a → HasLegalMove (applyMove e.position a) ∧
        needed (home.upperWith hi) (applyMove e.position a) ≤ tick e.position e.bound a)
    (p : Position) :
    UpperOK noKeys c (extend c home hi) p := by
  by_cases turn : p.sideToMove = c
  case neg => exact defender turn ok
  by_cases base : hi p ≤ home.upper p
  · apply upperOK_mono (hi := hi) _ _ (ok p)
    · simp [extend, turn, Table.upperWith, Nat.min_eq_right base]
    · intro q
      unfold extend Table.upperWith
      split <;> exact Nat.min_le_right _ _
  have same : extend c home hi p = home.upper p := by
    simp [extend, turn, Table.upperWith, Nat.min_eq_left (Nat.le_of_not_ge base)]
  cases found : home.find? p with
  | none =>
    left
    simp [same, Table.upper, found]
  | some n =>
    obtain ⟨e, mem, key, bound⟩ := Table.find?_mem found
    have side : e.position.sideToMove = c := (congrArg PositionKey.sideToMove key).trans turn
    apply (upperOK_congr (respects c home r) key).mp
    have eq : extend c home hi e.position = e.bound := by
      rw [respects c home r _ _ key, same, bound]
      simp [Table.upper, found]
    refine .inr (.inr (.inr (.inr ?_)))
    rw [if_pos side]
    intro a leg
    obtain ⟨has, enough⟩ := support e mem side a leg
    have opp : (applyMove e.position a).sideToMove ≠ c := by
      simp [applyMove, side]
    refine ⟨.inr ?_, fun mate => mate.1.2 has⟩
    have le : extend c home hi (applyMove e.position a) ≤ tick e.position e.bound a := by
      rw [extend, if_neg opp]
      exact Nat.le_trans (Nat.min_le_left _ _) enough
    unfold tick at le
    rw [eq]
    split at le <;> rename_i reset
    · rw [if_pos reset]
      omega
    rw [if_neg reset]
    exact .inr le

theorem valid (r : Respects hi) (ok : ∀ q, UpperOK noKeys c hi q)
    (checked : check c home exits = true) (done : answers hi exits = true) :
    ∀ p, UpperOK noKeys c (extend c home hi) p := by
  refine valid_of_replies r ok ?_
  intro e mem _ a leg
  have row := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp checked e (Array.mem_toList_iff.mpr mem))
  exact reply_ok r done (List.all_eq_true.mp row.2 a ((mem_fastLegalMoves_iff _ _).mpr leg))

/-- When White defends, the initial position needs a legal reply
    entering the table. When Black defends, it needs a row. -/
def starts (c : Color) (home : Table) : Bool :=
  if c = .white then listed home initialPosition 0
  else (fastLegalMoves initialPosition).any fun d =>
    listed home (applyMove initialPosition d) (tick initialPosition 0 d)

theorem start_ok (hi : Upper) (start : starts c home = true) :
    extend c home hi initialPosition ≤ 0 := by
  cases c
  · obtain ⟨_, hit, le⟩ := listed_iff.mp start
    change min (home.upper initialPosition) _ ≤ 0
    apply Nat.le_trans (Nat.min_le_left _ _)
    simpa [Table.upper, hit] using le
  · obtain ⟨m, mem, yes⟩ := List.any_eq_true.mp start
    obtain ⟨n, hit, le⟩ := listed_iff.mp yes
    have low : home.upperWith hi (applyMove initialPosition m) ≤ tick initialPosition 0 m := by
      apply Nat.le_trans (Nat.min_le_left _ _)
      simp only [Table.upper, hit, Option.getD_some]
      exact le
    change min (needed (home.upperWith hi) initialPosition) _ ≤ 0
    exact Nat.le_trans (Nat.min_le_left _ _) (needed_le.mpr (.inr
      ⟨m, (mem_fastLegalMoves_iff _ _).mp mem, cost_le low⟩))

/-- The extended defense uses the table on attacking turns. No
    full-game reference search or history replay is needed. -/
def finish (base : Forward.Defenses) (home exits : Color → Table)
    (start : ∀ c, starts c (home c) = true)
    (checked : ∀ c, check c (home c) (exits c) = true)
    (done : ∀ c, answers (base.bound c) (exits c) = true) : WeakSolution :=
  let safe := fun c => valid (base.respects c) (base.valid c) (checked c) (done c)
  let root := fun c => start_ok (base.bound c) (start c)
  let live : HasLegalMove initialPosition := ⟨⟨Square.e2, Square.e4, none⟩, by decide⟩
  Bounds.draw (safe .white) (safe .black) (root .white) (root .black)
    (fun h => h.1.2 live) (fun h => h.1.2 live)

end SolveChess.Horizon.Replies
