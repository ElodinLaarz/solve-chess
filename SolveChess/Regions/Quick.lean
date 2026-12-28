import SolveChess.Regions.Credit

/-! # A faster test for explicit defenses

`Replay.upperEntry` asks after every move whether the attacker has mated,
which lists the legal moves of every successor. A stored position can
answer that question once, for all the moves that reach it. This is the
fastest explicit control for the region experiments. It proves the same
statements from the same trees.
-/

namespace SolveChess.Regions.Quick

open Bounds Frozen Replay

/-- The attacker has only a king, or the position is stored at zero. -/
def held (a : Color) (t : Tree) (p : Position) : Bool :=
  (match t.find (code p) with
    | some 0 => true
    | _ => false) || decide (OnlyKing a p.board)

/-- One stored position. The defender needs a move into the tree, or no
    legal move and no check. -/
def entry (a : Color) (t : Tree) (k _v : Nat) : Bool :=
  let p := decode k
  let ms := fastLegalMoves p
  Nat.beq (code p) k &&
    if p.sideToMove = a then ms.all fun m => held a t (applyMove p m)
    else (ms.any fun m => held a t (applyMove p m)) ||
      (ms.isEmpty && !Fast.fastInCheck p.board p.sideToMove)

variable {a : Color} {t : Tree} {p : Position}

private theorem mem_of_key {p q : Position} (eq : positionKey q = positionKey p) (m : Move) :
    m ∈ fastLegalMoves q ↔ IsLegalMove p m :=
  (mem_fastLegalMoves_iff q m).trans (isLegalMove_iff_of_positionKey_eq eq m)

private theorem board_of_key {p q : Position} (eq : positionKey q = positionKey p) :
    q.board = p.board := congrArg PositionKey.board eq

private theorem turn_of_key {p q : Position} (eq : positionKey q = positionKey p) :
    q.sideToMove = p.sideToMove := congrArg PositionKey.sideToMove eq

private theorem stored (ok : t.all (entry a t) = true) {v : Nat} (h : t.find (code p) = some v) :
    if p.sideToMove = a then ∀ m, IsLegalMove p m → held a t (applyMove p m) = true
    else (∃ m, IsLegalMove p m ∧ held a t (applyMove p m) = true) ∨
      (¬ HasLegalMove p ∧ ¬ InCheck p.board p.sideToMove) := by
  have pass := Tree.all_spec ok _ (Tree.find_mem h)
  simp only [entry, Bool.and_eq_true] at pass
  obtain ⟨same, pass⟩ := pass
  have eq : positionKey (decode (code p)) = positionKey p :=
    keyCode_inj (Nat.eq_of_beq_eq_true same)
  have board := board_of_key eq
  have turn := turn_of_key eq
  have legal := fun m => mem_of_key eq m
  simp only [turn, board, applyMove_eq_of_positionKey_eq eq] at pass
  split <;> rename_i side
  · rw [if_pos side] at pass
    exact fun m hm => List.all_eq_true.mp pass m ((legal m).mpr hm)
  · rw [if_neg side, Bool.or_eq_true] at pass
    rcases pass with some | none
    · obtain ⟨m, hm, yes⟩ := List.any_eq_true.mp some
      exact .inl ⟨m, (legal m).mp hm, yes⟩
    · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at none
      refine .inr ⟨fun ⟨m, hm⟩ => ?_, fun chk => ?_⟩
      · have := (legal m).mpr hm
        rw [none.1] at this; cases this
      · rw [Fast.fastInCheck_iff.mpr chk] at none; cases none.2

private theorem held_cases (h : held a t p = true) :
    t.find (code p) = some 0 ∨ OnlyKing a p.board := by
  simp only [held, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · left; split at h <;> simp_all
  · exact .inr h

/-- The bound is the one `Replay.Tree.upper` reads. -/
theorem upper_ok (ok : t.all (entry a t) = true) (p : Position) :
    UpperOK noKeys a (t.upper (loneKing a)) p := by
  have rule := loneKing_ok noKeys a
  have le (q : Position) : t.upper (loneKing a) q ≤ loneKing a q := by
    rw [Tree.upper_eq]; exact Nat.min_le_right _ _
  by_cases lone : OnlyKing a p.board
  · exact upperOK_mono (Nat.le_antisymm (le p) (by rw [loneKing_eq_zero lone]; exact Nat.zero_le _))
      le (rule p)
  cases found : t.find (code p) with
  | none =>
    refine upperOK_mono ?_ le (rule p)
    rw [Tree.upper_eq, found]
    simp [loneKing, lone]
  | some v =>
    have zero {q : Position} (h : held a t q = true) : t.upper (loneKing a) q = 0 := by
      rw [Tree.upper_eq]
      rcases held_cases h with f | f
      · simp [f]
      · simp [loneKing_eq_zero f]
    have stops {m : Move} (leg : IsLegalMove p m) (h : held a t (applyMove p m) = true) :
        Stops noKeys a (t.upper (loneKing a)) p m := by
      refine ⟨.inr ?_, fun mate => ?_⟩
      · split
        · exact zero h
        · exact .inr (by rw [zero h]; exact Nat.zero_le _)
      · have turn : p.sideToMove = a := by have := mate.2; simpa [applyMove] using this
        rcases held_cases h with f | f
        · have pass := stored ok f
          have ne : (applyMove p m).sideToMove ≠ a := by
            simp only [applyMove, turn]; cases a <;> decide
          rw [if_neg ne] at pass
          rcases pass with ⟨n, hn, -⟩ | ⟨-, calm⟩
          · exact mate.1.2 ⟨n, hn⟩
          · exact calm mate.1.1
        · have := f.no_check (turn ▸ leg.2)
          refine this ?_
          have chk := mate.1.1
          rwa [show (applyMove p m).sideToMove = a.opponent by simp [applyMove, turn]] at chk
    have pass := stored ok found
    by_cases side : p.sideToMove = a
    · rw [if_pos side] at pass
      refine .inr (.inr (.inr (.inr ?_)))
      rw [if_pos side]
      exact fun m hm => stops hm (pass m hm)
    · rw [if_neg side] at pass
      rcases pass with ⟨m, hm, yes⟩ | ⟨nil, -⟩
      · refine .inr (.inr (.inr (.inr ?_)))
        rw [if_neg side]
        exact ⟨m, hm, stops hm yes⟩
      · exact .inr (.inr (.inl nil))

end SolveChess.Regions.Quick
