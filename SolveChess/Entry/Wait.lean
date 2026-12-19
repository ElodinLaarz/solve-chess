import SolveChess.Entry.Challenge

/-! # Maintaining the formation by moving only a rook -/

namespace SolveChess.Entry

open Shelter Fast Square

variable {p : Position} {c : Color} {out : Bool}

def corner (c : Color) (out : Bool) : Square :=
  if c = .white then (if out then b8 else a8) else (if out then b1 else a1)

def slide (c : Color) (out : Bool) : Move := ⟨corner c out, corner c (!out), none⟩

/-- The quiet move if no capture is available. -/
def plan (c : Color) (p : Position) : Move :=
  let knight := some (⟨c.opponent, .knight⟩ : Piece)
  if p.board (flank c).fromSq == knight then flank c
  else if p.board (corner c true) == knight then
    ⟨corner c true, if c = .white then c6 else c3, none⟩
  else slide c (p.board (corner c false) == none)

theorem Intact.plan_eq (ok : Intact c p out) : plan c p = slide c out := by
  have a := rank_fit.mp ok.fit (flank c).fromSq (by cases c <;> decide)
  have b := rank_fit.mp ok.fit (corner c true) (by cases c <;> decide)
  have d := rank_fit.mp ok.fit (corner c false) (by cases c <;> decide)
  simp only [plan, a, b, d]
  cases c <;> cases out <;> rfl

private theorem transfer (ok : Intact c p out) : Intact c (applyMove p (slide c out)) (!out) := by
  let s := corner c out
  let t := corner c (!out)
  have src : p.board s = some ⟨c.opponent, .rook⟩ :=
    ok.fit.fixed (by unfold s; cases c <;> cases out <;> rfl)
  have update : (applyMove p (slide c out)).board =
      (p.board.set s none).set t (some ⟨c.opponent, .rook⟩) := by
    change applyBoard p.board ⟨s, t, none⟩ = _
    simp [applyBoard, src]
  constructor
  · rw [update, rank_fit]
    intro u near
    have swap : ((layout c out).set s none).set t (some ⟨c.opponent, .rook⟩) =
        layout c (!out) := by
      unfold s t
      cases c <;> cases out <;> decide +kernel
    rw [← swap]
    by_cases a : u = t
    · simp [a]
    by_cases b : u = s
    · subst u
      simp [a]
    simp [a, b, rank_fit.mp ok.fit _ near]
  · rw [update]
    exact (ok.loc.set _ (by simp)).set _ (by simp)

theorem Intact.wait (ok : Intact c p out) (turn : p.sideToMove = c.opponent) :
    IsLegalMove p (plan c p) ∧ (applyMove p (plan c p)).sideToMove = c ∧
    (applyMove p (plan c p)).enPassant = none ∧ Intact c (applyMove p (plan c p)) (!out) := by
  rw [ok.plan_eq]
  have src : p.board (corner c out) = some ⟨c.opponent, .rook⟩ :=
    ok.fit.fixed (by cases c <;> cases out <;> rfl)
  have empty : p.board (corner c (!out)) = none :=
    ok.fit.fixed (by cases c <;> cases out <;> rfl)
  have hit : PieceAttacks p.board ⟨c.opponent, .rook⟩ (corner c out) (corner c (!out)) := by
    have clear : between (corner c out) (corner c (!out)) = [] := by
      cases c <;> cases out <;> decide +kernel
    simp [PieceAttacks, pathClear_iff, clear]
    cases c <;> cases out <;> decide +kernel
  have next := transfer ok
  refine ⟨⟨?_, ?_⟩, by simp [applyMove, turn], by simp [slide, applyMove, src], next⟩
  · refine ⟨hit.1, by simp [slide, empty], ?_⟩
    simp only [slide, src, turn]
    exact ⟨trivial, trivial, hit⟩
  · rw [turn]
    exact next.fit.safe next.loc (safe c (!out))

end SolveChess.Entry
