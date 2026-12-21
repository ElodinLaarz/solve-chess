import SolveChess.Wall.Shape

/-! # A bishop cannot pass its own pawn row -/

namespace SolveChess.Wall

variable {g : Wall} {b : Board} {s t : Square} {c : Color}

/-- On a diagonal, the file after a given number of steps is still
    on the board. The file and rank change by the same magnitude. -/
private theorem step (a b : Fin 8) (n : Nat) (le : n ≤ ((b.val : Int) - a.val).natAbs) :
    ∃ z : Fin 8, (z.val : Int) = a.val + (n : Int) * stepSign (b.val - (a.val : Int)) ∧
      ((z.val : Int) - a.val).natAbs = n ∧ min a.val b.val ≤ z.val ∧ z.val ≤ max a.val b.val := by
  by_cases h : (b.val : Int) - a.val > 0
  · refine ⟨⟨a.val + n, by omega⟩, ?_⟩
    simp only [stepSign, if_pos h, Int.mul_one]
    omega
  by_cases l : (b.val : Int) - a.val < 0
  · refine ⟨⟨a.val - n, by omega⟩, ?_⟩
    simp only [stepSign, if_neg h, if_pos l, Int.mul_neg, Int.mul_one]
    omega
  exact ⟨a, by simp only [stepSign, if_neg h, if_neg l, Int.mul_zero]; omega⟩

private theorem tint_on_line (color : g.tint c s)
    (diag : (s.fileDiff t).natAbs = (s.rankDiff t).natAbs) : g.tint c t := by
  simp only [tint, Square.fileDiff, Square.rankDiff] at *
  omega

theorem bishop (h : g.Fits b) (a : g.rear c s) (color : g.tint c s)
    (diag : (s.fileDiff t).natAbs = (s.rankDiff t).natAbs) (clear : PathClear b s t)
    (free : ¬ g.pawn c t) : g.rear c t ∧ g.tint c t := by
  have tone := tint_on_line color diag
  refine ⟨?_, tone⟩
  apply Classical.byContradiction
  intro out
  let r := if c = .white then g.middle.val - 1 else g.middle.val + 1
  let n := ((r : Int) - s.rank.val).natAbs
  have gap : t.rank.val ≠ r := by
    intro equal
    apply free
    refine ⟨tone, .inr ?_⟩
    cases c <;> simp [rear, r] at * <;> omega
  have dist : 1 ≤ n ∧ n < (s.rankDiff t).natAbs := by
    cases c <;> simp [rear, Square.rankDiff, n, r] at * <;> omega
  have len : n ≤ (s.fileDiff t).natAbs := by omega
  obtain ⟨file, hf, df, _, _⟩ := step s.file t.file n len
  obtain ⟨rank, hr, dr, lo, hi⟩ := step s.rank t.rank n (Nat.le_of_lt dist.2)
  let u : Square := ⟨file, rank⟩
  have between : raySquare? s t n = some u := by
    apply Fast.ofInt?_eq_some.mpr
    exact ⟨hf.symm, hr.symm⟩
  have wall : g.pawn c u := by
    refine ⟨tint_on_line color (df.trans dr.symm), ?_⟩
    cases c <;> simp [rear, n, r, u] at * <;> omega
  have empty := clear ⟨n, Nat.lt_of_lt_of_le dist.2 (Nat.le_max_right _ _)⟩ dist.1
  simp [between, h.1 _ _ wall] at empty

end SolveChess.Wall
