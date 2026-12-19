import SolveChess.Duel
import SolveChess.SparseBands

/-! # Checking the defense against Black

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

private theorem band30 : checkBand .black againstBlack g30 = true := by
  verifyBand 54 split 1

private theorem band31 : checkBand .black againstBlack g31 = true := by
  apply Local.pass; decide +kernel

private theorem band32 : checkBand .black againstBlack g32 = true := by
  apply Local.pass; decide +kernel

private theorem band33 : checkBand .black againstBlack g33 = true := by
  verifyBand 13 split 4

private theorem band34 : checkBand .black againstBlack g34 = true := by
  verifyBand 3 split 21

private theorem band35 : checkBand .black againstBlack g35 = true := by
  verifyBand 3 split 21

private theorem band36 : checkBand .black againstBlack g36 = true := by
  apply Local.pass; decide +kernel

private theorem band37 : checkBand .black againstBlack g37 = true := by
  apply Local.pass; decide +kernel

private theorem band38 : checkBand .black againstBlack g38 = true := by
  verifyBand 10 split 6

private theorem band39 : checkBand .black againstBlack g39 = true := by
  verifyBand 2 split 31

private theorem band40 : checkBand .black againstBlack g40 = true := by
  verifyBand 12 split 5

private theorem band41 : checkBand .black againstBlack g41 = true := by
  verifyBand 13 split 4

private theorem band42 : checkBand .black againstBlack g42 = true := by
  verifyBand 5 split 12

private theorem band43 : checkBand .black againstBlack g43 = true := by
  verifyBand 13 split 4

private theorem band44 : checkBand .black againstBlack g44 = true := by
  verifyBand 8 split 7

private theorem band45 : checkBand .black againstBlack g45 = true := by
  verifyBand 59 split 1

private theorem band46 : checkBand .black againstBlack g46 = true := by
  verifyBand 61 split 1

private theorem band47 : checkBand .black againstBlack g47 = true := by
  verifyBand 61 split 1

private theorem band48 : checkBand .black againstBlack g48 = true := by
  verifyBand 3 split 21

private theorem band49 : checkBand .black againstBlack g49 = true := by
  verifyBand 33 split 1

private theorem band50 : checkBand .black againstBlack g50 = true := by
  verifyBand 4 split 15

private theorem band51 : checkBand .black againstBlack g51 = true := by
  apply Local.pass; decide +kernel

private theorem band52 : checkBand .black againstBlack g52 = true := by
  apply Local.pass; decide +kernel

private theorem band53 : checkBand .black againstBlack g53 = true := by
  verifyBand 14 split 4

private theorem band54 : checkBand .black againstBlack g54 = true := by
  apply Local.pass; decide +kernel

private theorem band55 : checkBand .black againstBlack g55 = true := by
  verifyBand 3 split 21

private theorem band56 : checkBand .black againstBlack g56 = true := by
  verifyBand 10 split 6

private theorem band57 : checkBand .black againstBlack g57 = true := by
  verifyBand 2 split 31

private theorem band58 : checkBand .black againstBlack g58 = true := by
  verifyBand 12 split 5

private theorem band59 : checkBand .black againstBlack g59 = true := by
  verifyBand 14 split 4

private theorem band60 : checkBand .black againstBlack g60 = true := by
  verifyBand 6 split 10

private theorem band61 : checkBand .black againstBlack g61 = true := by
  apply Local.pass; decide +kernel

private theorem band62 : checkBand .black againstBlack g62 = true := by
  verifyBand 31 split 2

private theorem band63 : checkBand .black againstBlack g63 = true := by
  verifyBand 7 split 9

private theorem band64 : checkBand .black againstBlack g64 = true := by
  verifyBand 9 split 7

private theorem band65 : checkBand .black againstBlack g65 = true := by
  verifyBand 3 split 21

private theorem band66 : checkBand .black againstBlack g66 = true := by
  verifyBand 13 split 4

private theorem band67 : checkBand .black againstBlack g67 = true := by
  verifyBand 3 split 21

private theorem band68 : checkBand .black againstBlack g68 = true := by
  apply Local.pass; decide +kernel

private theorem band69 : checkBand .black againstBlack g69 = true := by
  verifyBand 14 split 4

private theorem band70 : checkBand .black againstBlack g70 = true := by
  verifyBand 5 split 12

theorem blackChecked : accepts .black againstBlack start = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  simp only [check, againstBlack, List.all_cons, Bool.and_eq_true]
  exact ⟨band30, band31, band32, band33, band34, band35, band36, band37, band38,
    band39, band40, band41, band42, band43, band44, band45, band46, band47,
    band48, band49, band50, band51, band52, band53, band54, band55, band56,
    band57, band58, band59, band60, band61, band62, band63, band64, band65,
    band66, band67, band68, band69, band70, rfl⟩

end SolveChess.Duel
