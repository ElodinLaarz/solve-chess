import SolveChess.Exact
import SolveChess.ClockProfile

/-! # Completeness of the exact table checker

A closed table has a visible row for every legal successor. Its canonical
label is the number of winning clocks in 0 through 149. In particular,
mate gets 150 even though the result there also holds at larger clocks.
The optimized checker accepts precisely those labels on a closed table.
-/

namespace SolveChess.Bounds

open Frozen

/-- The reference threshold. This is a specification, expensive to evaluate. -/
def cutoff (c : Color) (p : Position) : Nat :=
  if wins noKeys c p 0 then latest noKeys c p 149 + 1 else 0

theorem cutoff_le (c : Color) (p : Position) : cutoff c p ≤ 150 := by
  have := latest_le noKeys c p 149
  unfold cutoff
  split <;> omega

theorem cutoff_congr (c : Color) : Respects (cutoff c) := by
  intro p q h
  simp only [cutoff, wins_congr h, latest_congr h]

theorem cutoff_iff {c : Color} {p : Position} {k : Nat} (small : k < 150) :
    wins noKeys c p k = true ↔ k < cutoff c p := by
  unfold cutoff
  split
  · rename_i win
    constructor
    · intro w
      exact Nat.lt_succ_of_le (latest_spec w (show k ≤ 149 by omega)).1
    · intro lt
      exact wins_mono (latest_spec win (show 0 ≤ 149 by decide)).2
        (Nat.le_of_lt_succ lt) (fun _ h => h)
  · rename_i lost
    exact ⟨fun w => (lost (wins_mono w (Nat.zero_le _) (fun _ h => h))).elim,
      fun h => (Nat.not_lt_zero _ h).elim⟩

theorem mate_cutoff {c : Color} {p : Position} :
    Mate c p ↔ cutoff c p = 150 ∧ p.sideToMove ≠ c := by
  constructor
  · intro m
    have := (cutoff_iff (by decide : 149 < 150)).mp (mate_wins m noKeys 149)
    have := cutoff_le c p
    exact ⟨by omega, by rw [← m.2]; exact Color.self_ne_opponent _⟩
  · rintro ⟨eq, side⟩
    have h : wins noKeys c p 149 = true := (cutoff_iff (by decide)).mpr (by omega)
    rcases wins_spec.mp h with m | ⟨_, turn, _⟩
    · exact m
    · have := turn.resolve_left side
      omega

namespace Table

variable {c : Color} {t : Table} {gen : Position → List Move}

/-- Only successors of stored rows need to be present. In particular
    this does not require enumerating unreachable material families. -/
def Closed (t : Table) : Prop :=
  ∀ e ∈ t.entries.toList, ∀ m, IsLegalMove e.position m →
    ∃ n, t.find? (applyMove e.position m) = some n

/-- A move preserves the last winning clock or stops a win at the first
    failing clock. The two tests can use the same child label. -/
private theorem judge_spec {p : Position} {m : Move} {n : Nat}
    (hit : t.find? (applyMove p m) = some (cutoff c (applyMove p m))) :
    (0 < n → ((judge c t n p m).1 = true ↔ Good noKeys c p (n - 1) m)) ∧
    ((judge c t n p m).2 = true ↔ ¬ Good noKeys c p n m) := by
  have step (i : Nat) : Good noKeys c p i m ↔ Mate c (applyMove p m) ∨
      tick p i m < 100 ∧ tick p i m < cutoff c (applyMove p m) := by
    rw [good_iff]
    apply or_congr_right
    exact ⟨fun ⟨lt, _, w⟩ => ⟨lt, (cutoff_iff (by omega)).mp w⟩,
      fun ⟨lt, w⟩ => ⟨lt, rfl, (cutoff_iff (by omega)).mpr w⟩⟩
  unfold judge
  dsimp only
  rw [hit]
  by_cases reset : resetsHalfMoveClock p m = true <;>
    by_cases side : (applyMove p m).sideToMove = c <;>
    simp [step, mate_cutoff, tick, reset, matedOf, side] <;> omega

private theorem pass {p : Position} {moves : List Move} (spec : ∀ m, m ∈ moves ↔ IsLegalMove p m)
    (here : t.find? p = some (cutoff c p))
    (children : ∀ m, IsLegalMove p m →
      t.find? (applyMove p m) = some (cutoff c (applyMove p m))) :
    t.exactOkWith c p moves = true := by
  unfold exactOkWith
  rw [here]
  dsimp only
  by_cases empty : moves.isEmpty = true
  · rw [if_pos empty]
    have none : ¬ HasLegalMove p := by
      rintro ⟨m, hm⟩
      have := (spec m).mpr hm
      simp [List.isEmpty_iff.mp empty] at this
    split
    · rename_i mate
      exact beq_iff_eq.mpr (mate_cutoff.mp ⟨⟨mate.1, none⟩, mate.2⟩).1
    · rename_i nm
      apply beq_iff_eq.mpr
      apply Classical.byContradiction
      intro nz
      have win := (cutoff_iff (by decide : 0 < 150)).mpr (Nat.pos_of_ne_zero nz)
      rcases wins_spec.mp win with mate | ⟨_, _, legal, _⟩
      · exact nm ⟨mate.1.1, mate.2⟩
      · exact none legal
  rw [if_neg empty]
  have legal : HasLegalMove p := by
    cases eq : moves with
    | nil => simp [eq] at empty
    | cons m _ => exact ⟨m, (spec m).mp (by simp [eq])⟩
  have le := cutoff_le c p
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · by_cases zero : cutoff c p = 0
    · exact .inl zero
    have pos := Nat.pos_of_ne_zero zero
    have win := (cutoff_iff (c := c) (p := p) (show cutoff c p - 1 < 150 by omega)).mpr (by omega)
    rcases wins_spec.mp win with mate | ⟨_, turn, _, pieces, step⟩
    · exact (mate.1.2 legal).elim
    refine .inr ⟨⟨⟨le, turn.imp_right (by omega)⟩, pieces⟩, ?_⟩
    split at step <;> rename_i side
    · rw [if_pos side]
      obtain ⟨m, hm, good⟩ := step
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨m, (spec m).mpr hm, rfl⟩,
        ((judge_spec (children m hm)).1 pos).mpr good⟩
    · rw [if_neg side]
      apply List.all_eq_true.mpr
      intro j hj
      obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hj
      have hm := (spec m).mp mem
      exact ((judge_spec (children m hm)).1 pos).mpr (step m hm)
  · by_cases limit : 150 ≤ cutoff c p ∨ (p.sideToMove ≠ c ∧ 100 ≤ cutoff c p)
    · exact .inl (.inl limit)
    by_cases bare : OnlyNonAdjacentKings p.board
    · exact .inl (.inr bare)
    have lt : cutoff c p < 150 := by omega
    have turn : p.sideToMove = c ∨ cutoff c p < 100 := by
      by_cases side : p.sideToMove = c <;> simp [side] at limit ⊢ <;> omega
    have fail : ¬ wins noKeys c p (cutoff c p) = true :=
      fun w => Nat.lt_irrefl _ ((cutoff_iff lt).mp w)
    rw [wins_spec] at fail
    right
    split <;> rename_i side
    · rw [if_pos side] at fail
      apply List.all_eq_true.mpr
      intro j hj
      obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hj
      have hm := (spec m).mp mem
      exact (judge_spec (children m hm)).2.mpr (fun good =>
        fail (.inr ⟨lt, turn, legal, bare, m, hm, good⟩))
    · rw [if_neg side] at fail
      have bad : ¬ ∀ m, IsLegalMove p m → Good noKeys c p (cutoff c p) m :=
        fun step => fail (.inr ⟨lt, turn, legal, bare, step⟩)
      obtain ⟨m, hm, refute⟩ := (show ∃ m, IsLegalMove p m ∧ ¬ Good noKeys c p (cutoff c p) m by
        simpa only [Classical.not_forall, exists_prop] using bad)
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨m, (spec m).mpr hm, rfl⟩,
        (judge_spec (children m hm)).2.mpr refute⟩

/-- Acceptance forces the canonical number even on a sparse table.
    Checkmate is special because every clock gives the same result. -/
theorem Accepted.cutoff_eq (ok : Accepted c t gen) {p : Position} {n : Nat}
    (h : t.find? p = some n) : cutoff c p = n := by
  by_cases mate : Mate c p
  · exact (mate_cutoff.mp mate).1.trans ((label ok h).mp mate).1.symm
  have bound : n ≤ 150 := by
    apply Nat.le_of_not_lt
    intro lt
    rcases wins_spec.mp ((exact_value ok h 150).mpr (.inr lt)) with m | ⟨small, _⟩
    · exact mate m
    · omega
  have le := cutoff_le c p
  have iff (k) (lt : k < 150) : k < cutoff c p ↔ k < n := by
    rw [← cutoff_iff lt, exact_value ok h, or_iff_right mate]
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt => Nat.lt_irrefl n ((iff n (by omega)).mp lt)
  · exact Nat.le_of_not_lt fun lt => Nat.lt_irrefl _ ((iff _ (by omega)).mpr lt)

/-- On a successor-closed table, with a correct move generator, the
    optimized test checks exactly visibility and the canonical labels. -/
theorem accepted_iff (spec : ∀ p m, m ∈ gen p ↔ IsLegalMove p m)
    (closed : t.Closed) :
    Accepted c t gen ↔ ∀ e ∈ t.entries.toList,
      t.shows e = true ∧ e.bound = cutoff c e.position := by
  constructor
  · intro ok e he
    have showRow := (Bool.and_eq_true _ _).mp (ok.2 e he) |>.1
    exact ⟨showRow, (ok.cutoff_eq (shows_iff.mp showRow)).symm⟩
  · intro rows
    refine ⟨spec, fun e he => (Bool.and_eq_true _ _).mpr ⟨(rows e he).1, ?_⟩⟩
    apply pass (spec e.position)
    · rw [← (rows e he).2]
      exact shows_iff.mp (rows e he).1
    intro m hm
    obtain ⟨n, hit⟩ := closed e he m hm
    obtain ⟨child, mem, key, bound⟩ := find?_mem hit
    rw [hit, ← bound, (rows child (Array.mem_toList_iff.mpr mem)).2, cutoff_congr c _ _ key]

end Table
end SolveChess.Bounds
