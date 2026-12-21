import SolveChess.Fifth.Test

/-! # Splitting the fifth-turn proof at the first two attacking moves -/

namespace SolveChess.Fifth

open Horizon Shelter Square

def root (c : Color) : Position :=
  if c = .white then initialPosition else applyMove initialPosition (start initialPosition)

def pair (p : Position) (m : Move) : Position :=
  let q := applyMove p m
  applyMove q (start q)

def branch (c : Color) (a : Move) : Bool :=
  let q := pair (root c) a
  (attacks q).all fun b =>
    let p := pair q b
    (attacks p).all (third c p)

theorem join {c : Color} (ok : (attacks (root c)).all (branch c) = true) :
    check c (if c = .white then 4 else 5) initialPosition = true := by
  suffices h : check c 4 (root c) = true by
    cases c with
    | white => exact h
    | black =>
      change check .black 5 initialPosition = true
      rw [check, if_neg (by decide +kernel)]
      exact h
  have side : (root c).sideToMove = c := by cases c <;> rfl
  rw [check, if_pos side]
  apply List.all_eq_true.mpr
  intro a mem
  apply (Bool.or_eq_true _ _).mpr
  left
  have first : (applyMove (root c) a).sideToMove ≠ c := by simp [applyMove, side]
  rw [check, if_neg first]
  change check c 2 (pair (root c) a) = true
  have turn : (pair (root c) a).sideToMove = c := by simp [pair, applyMove, side]
  rw [check, if_pos turn]
  apply List.all_eq_true.mpr
  intro b hit
  apply (Bool.or_eq_true _ _).mpr
  left
  rw [check, if_neg (by simp [applyMove, turn])]
  change check c 0 (pair (pair (root c) a) b) = true
  rw [check]
  have branchOk := List.all_eq_true.mp ok a mem
  unfold branch at branchOk
  dsimp only at branchOk
  exact List.all_eq_true.mp branchOk b hit

theorem next {xs : List Move} {f : Move → Bool} (k : Nat)
    (front : (xs.take k).all f = true)
    (rest : (xs.drop k).all f = true) : xs.all f = true := by
  rw [← List.take_append_drop k xs, List.all_append, front, rest]
  rfl

theorem one {xs : List Move} {f : Move → Bool}
    (head : f (xs.headD ⟨a2, a3, none⟩) = true)
    (tail : (xs.drop 1).all f = true) : xs.all f = true := by
  cases xs with
  | nil => rfl
  | cons x xs => exact (Bool.and_eq_true _ _).mpr ⟨head, tail⟩

end SolveChess.Fifth
