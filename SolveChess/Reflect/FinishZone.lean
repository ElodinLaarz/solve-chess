import SolveChess.Reflect.FinishSound

/-! # Reusing solved continuations in an opening proof

Recognize every position in a checked tree by its repetition key.
At the other player's turn a single legal move into that set suffices.
A repeat or a late clock may save the losing player, but neither can
turn this defense into a loss.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon Bounds Frozen

variable {ps : List Position} {p q : Position} {xs : List Case} {b : Book} {hi : Upper}

def collect (xs : List Case) : List Position :=
  xs.flatMap fun x => nodes x.depth x.position x.tree

theorem closed (ok : xs.all Case.check = true) : Closed (collect xs) := by
  intro p mem a leg
  obtain ⟨x, h, hit⟩ := List.mem_flatMap.mp mem
  have pass := List.all_eq_true.mp ok x h
  obtain ⟨paths, checked⟩ := (Bool.and_eq_true _ _).mp pass
  have side : x.position.sideToMove = .white := eq_of_beq ((Bool.and_eq_true _ _).mp paths).2
  obtain ⟨d, can, next⟩ := (sound side checked).2 _ hit a leg
  exact ⟨d, can, List.mem_flatMap.mpr ⟨x, h, next⟩⟩

def known (ps : List Position) (p : Position) : Bool :=
  ps.any fun q => sameKey (positionKey q) (positionKey p)

theorem known_iff : known ps p = true ↔
    ∃ q ∈ ps, positionKey q = positionKey p := by
  simp only [known, List.any_eq_true, sameKey_iff]

theorem return_to (h : Closed ps) (hit : known ps p = true) {a : Move}
    (leg : IsLegalMove p a) :
    ∃ d, IsLegalMove (applyMove p a) d ∧ known ps (applyMove (applyMove p a) d) = true := by
  obtain ⟨q, mem, eq⟩ := known_iff.mp hit
  obtain ⟨d, can, next⟩ := h q mem a ((isLegalMove_iff_of_positionKey_eq eq _).mpr leg)
  rw [← applyMove_eq_of_positionKey_eq eq]
  exact ⟨d, can, known_iff.mpr ⟨_, next, rfl⟩⟩

def covered (ps : List Position) (p : Position) : Bool :=
  if p.sideToMove = .white then known ps p
  else (fastLegalMoves p).any fun d => known ps (applyMove p d)

def upper (ps : List Position) : Upper := fun p => if covered ps p then 0 else 150

theorem respects (ps : List Position) : Respects (upper ps) := by
  intro p q eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have same : covered ps p = covered ps q := by
    apply Bool.eq_iff_iff.mpr
    simp only [covered, side]
    split
    · simp only [known_iff, eq]
    simp only [List.any_eq_true, mem_fastLegalMoves_iff,
      isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]
  simp only [upper, same]

theorem valid (h : Closed ps) (p : Position) : UpperOK noKeys .white (upper ps) p := by
  by_cases hit : covered ps p = true
  case neg => exact .inl (by simp [upper, hit])
  refine .inr (.inr (.inr (.inr ?_)))
  have stop (a : Move) (next : covered ps (applyMove p a) = true)
      (safe : ¬ Mate .white (applyMove p a)) : Stops noKeys .white (upper ps) p a := by
    refine ⟨.inr ?_, safe⟩
    simp [upper, next]
  unfold covered at hit
  split at hit <;> rename_i turn
  · rw [if_pos turn]
    intro a leg
    obtain ⟨d, can, back⟩ := return_to h hit leg
    apply stop
    · rw [covered, if_neg (by simp [applyMove, turn, Color.opponent])]
      exact List.any_eq_true.mpr ⟨d, (mem_fastLegalMoves_iff _ _).mpr can, back⟩
    exact fun mat => mat.1.2 ⟨_, can⟩
  rw [if_neg turn]
  obtain ⟨d, mem, back⟩ := List.any_eq_true.mp hit
  refine ⟨d, (mem_fastLegalMoves_iff _ _).mp mem, stop _ ?_ ?_⟩
  · rw [covered, if_pos (by simp [applyMove, opponent turn])]
    exact back
  intro mat
  exact turn (by simpa [applyMove] using mat.2)

def remaining (ps : List Position) (exits : Table) : List Entry :=
  exits.entries.toList.filter fun e => !covered ps e.position

/-- Supply a continuation only for the rows left over after pruning. -/
def finish (checked : check b = true) (h : Closed ps) (r : Respects hi)
    (safe : ∀ p, UpperOK noKeys .white hi p)
    (done : ∀ e ∈ remaining ps b.exits, hi e.position ≤ e.bound) : WeakSolution := by
  let combined : Upper := fun p => min (upper ps p) (hi p)
  have keys : Respects combined := by
    intro p q eq
    simp only [combined, respects ps _ _ eq, r _ _ eq]
  refine Develop.finish checked keys (upperOK_min (valid h) safe) ?_
  apply List.all_eq_true.mpr
  intro e mem
  apply decide_eq_true
  by_cases hit : covered ps e.position = true
  · simp [combined, upper, hit]
  exact Nat.le_trans (Nat.min_le_right _ _) (done e (List.mem_filter.mpr ⟨mem, by simp [hit]⟩))

end SolveChess.Reflect.Split.Develop.Finish
