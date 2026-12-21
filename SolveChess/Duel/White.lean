import SolveChess.Duel
import SolveChess.SparseBands

/-! # Checking the defense against White

Each proof checks all 64 attacker king squares. Split off a fixed
number of squares at a time, leaving the whole remaining suffix to
the last reduction. This bounds temporary memory during kernel replay.
-/

namespace SolveChess.Duel

open Bands

set_option Elab.async false
set_option maxHeartbeats 4000000

local macro "verifyBand " k:num " split " n:num : tactic =>
  `(tactic| (
    apply Local.pass
    iterate $n
      apply Local.splitAt $k
      · as_aux_lemma => decide +kernel
    decide +kernel))

private theorem band0 : checkBand .white againstWhite g0 = true := by
  apply Local.pass; decide +kernel

private theorem band1 : checkBand .white againstWhite g1 = true := by
  apply Local.pass; decide +kernel

private theorem band2 : checkBand .white againstWhite g2 = true := by
  verifyBand 6 split 10

private theorem band3 : checkBand .white againstWhite g3 = true := by
  verifyBand 1 split 63

private theorem band4 : checkBand .white againstWhite g4 = true := by
  verifyBand 3 split 21

private theorem band5 : checkBand .white againstWhite g5 = true := by
  verifyBand 13 split 4

private theorem band6 : checkBand .white againstWhite g6 = true := by
  verifyBand 3 split 21

private theorem band7 : checkBand .white againstWhite g7 = true := by
  verifyBand 8 split 7

private theorem band8 : checkBand .white againstWhite g8 = true := by
  verifyBand 6 split 10

private theorem band9 : checkBand .white againstWhite g9 = true := by
  verifyBand 13 split 4

private theorem band10 : checkBand .white againstWhite g10 = true := by
  apply Local.pass; decide +kernel

private theorem band11 : checkBand .white againstWhite g11 = true := by
  apply Local.pass; decide +kernel

private theorem band12 : checkBand .white againstWhite g12 = true := by
  apply Local.pass; decide +kernel

private theorem band13 : checkBand .white againstWhite g13 = true := by
  verifyBand 13 split 4

private theorem band14 : checkBand .white againstWhite g14 = true := by
  apply Local.pass; decide +kernel

private theorem band15 : checkBand .white againstWhite g15 = true := by
  verifyBand 21 split 3

private theorem band16 : checkBand .white againstWhite g16 = true := by
  verifyBand 3 split 21

private theorem band17 : checkBand .white againstWhite g17 = true := by
  verifyBand 6 split 10

private theorem band18 : checkBand .white againstWhite g18 = true := by
  verifyBand 1 split 63

private theorem band19 : checkBand .white againstWhite g19 = true := by
  verifyBand 4 split 15

private theorem band20 : checkBand .white againstWhite g20 = true := by
  verifyBand 13 split 4

private theorem band21 : checkBand .white againstWhite g21 = true := by
  apply Local.pass; decide +kernel

private theorem band22 : checkBand .white againstWhite g22 = true := by
  verifyBand 10 split 6

private theorem band23 : checkBand .white againstWhite g23 = true := by
  verifyBand 2 split 31

private theorem band24 : checkBand .white againstWhite g24 = true := by
  verifyBand 30 split 2

private theorem band25 : checkBand .white againstWhite g25 = true := by
  verifyBand 13 split 4

private theorem band26 : checkBand .white againstWhite g26 = true := by
  verifyBand 12 split 5

private theorem band27 : checkBand .white againstWhite g27 = true := by
  verifyBand 4 split 15

private theorem band28 : checkBand .white againstWhite g28 = true := by
  verifyBand 5 split 12

private theorem band29 : checkBand .white againstWhite g29 = true := by
  verifyBand 19 split 3

theorem whiteChecked : accepts .white againstWhite start = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  simp only [check, againstWhite, List.all_cons, Bool.and_eq_true]
  exact ⟨band0, band1, band2, band3, band4, band5, band6, band7, band8,
    band9, band10, band11, band12, band13, band14, band15, band16, band17,
    band18, band19, band20, band21, band22, band23, band24, band25, band26,
    band27, band28, band29, rfl⟩

end SolveChess.Duel
