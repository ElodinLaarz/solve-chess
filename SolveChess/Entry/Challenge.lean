import SolveChess.Entry.Geometry
import SolveChess.Entry.Army

/-! # The first entry always permits an immediate capture

A knight cannot jump to the home rank from outside the three ranks.
The pawn row blocks sliders. A pawn cannot advance three ranks. Thus
one of the checked recaptures applies as soon as the pattern changes.
-/

namespace SolveChess.Entry

open Contact Shelter Horizon

variable {c : Color} {p : Position} {out : Bool} {m : Move} {b : Board}

/-- The three home ranks match the chosen layout.
    The king condition rules out extra defending kings elsewhere. -/
structure Intact (c : Color) (p : Position) (out : Bool) : Prop where
  fit : Fits c p.board (ranks c out)
  loc : Located c p.board

private theorem contains (fit : Fits c b (ranks c out)) (s : Square) :
    ((layout c out) s).isSome.toNat ≤ ((army c.opponent b) s).isSome.toNat := by
  by_cases near : depth c s ≤ 2
  · rw [show army c.opponent b s = (b s).filter (fun x => x.color == c.opponent) from rfl,
      rank_fit.mp fit s near]
    have ok := no_attacker c out s
    cases eq : layout c out s with
    | none => simp
    | some x =>
      simp only [eq, Option.all_some, bne_iff_ne] at ok
      simp [Option.filter_some, Frozen.other ok]
  · have empty : layout c out s = none := by
      unfold layout
      dsimp only
      split <;> first | rfl | omega
    simp [empty]

theorem Intact.full (ok : Intact c p out) : 16 ≤ size c.opponent p.board := by
  have sixteen : count (layout c out) = 16 := by cases c <;> cases out <;> decide +kernel
  rw [← sixteen, size, count_eq, count_eq]
  induction Square.all with
  | nil => exact Nat.le_refl _
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (contains ok.fit s) ih

private theorem no_back {k : PieceKind} (fit : Fits c p.board (ranks c out))
    (side : p.sideToMove = c) (legal : IsLegalMove p m)
    (src : p.board m.fromSq = some ⟨c, k⟩) (far : 2 < depth c m.fromSq)
    (normal : ¬ IsCastleMove p m) : 0 < depth c m.toSq := by
  apply Nat.lt_of_not_ge
  intro zero
  have back : depth c m.toSq = 0 := by omega
  have dist : 2 < (m.fromSq.rankDiff m.toSq).natAbs := by
    cases c <;> simp only [depth, Square.rankDiff, ↓reduceIte, reduceCtorEq] at far back ⊢ <;> omega
  have facts := legal.1.2.2
  simp only [src] at facts
  by_cases pawn : k = .pawn
  · subst k
    have step : IsPseudoLegalPawnMove p m := facts.2
    rcases step.2.2 with ⟨_, dr, _⟩ | ⟨_, dr, _⟩ | ⟨_, dr, _⟩ | ep
    all_goals
      first | have dr := ep.2.2.1 | skip
      cases eq : p.sideToMove <;> simp [eq, pawnDir] at dr <;> omega
  have hit : PieceAttacks p.board ⟨c, k⟩ m.fromSq m.toSq := by
    cases k with
    | pawn => contradiction
    | king => exact (Or.resolve_right facts.2 normal).2
    | _ => exact facts.2.2
  obtain rfl := fit.onlyKnight (screened_home c out _ back) src hit
  simp only [PieceAttacks] at hit
  omega

def HasCapture (p : Position) : Prop :=
  ∃ d, IsLegalMove p d ∧ isCapture p d = true

theorem challenge (ok : Intact c p out) (side : p.sideToMove = c) (ep : p.enPassant = none)
    (legal : IsLegalMove p m) :
    Intact c (applyMove p m) out ∨
    (0 < depth c m.toSq ∧ depth c m.toSq ≤ 2 ∧
     IsLegalMove (applyMove p m) (response c m.toSq) ∧
     isCapture (applyMove p m) (response c m.toSq) = true) := by
  obtain ⟨fit, loc⟩ := ok
  by_cases big : IsCastleMove p m
  · have free : ∀ s : Square, s.rank = pawnPromoRank c.opponent → ranks c out s = .free := by
      intro s back
      have far : 2 < depth c s := by
        cases c <;> simp [depth, back, pawnPromoRank, Color.opponent] <;> decide
      simp [ranks, Nat.not_le.mpr far]
    obtain ⟨mask, king⟩ := castle fit loc side big free
    exact .inl ⟨mask, king⟩
  obtain ⟨k, src⟩ := source side legal
  have far : 2 < depth c m.fromSq := by
    apply Nat.lt_of_not_ge
    intro inside
    have no := no_attacker c out m.fromSq
    rw [← rank_fit.mp fit _ inside, src] at no
    simp at no
  have next := ordinary side ep legal src big
  have rest := fit.set (s := m.fromSq) (a := none) (by simp [ranks, Nat.not_le.mpr far, Cell.accepts])
  have king := loc.set m.fromSq (a := none) (by simp)
  by_cases near : depth c m.toSq ≤ 2
  · have lo := no_back fit side legal src far big
    have reply := (covered c out m.toSq lo near).legal rest king (p := applyMove p m)
      (by simp [applyMove, side]) next (side ▸ legal.2)
    exact .inr ⟨lo, near, reply, by simp [isCapture, response, next]⟩
  · left
    constructor
    · rw [next]
      exact rest.set (by simp [ranks, near, Cell.accepts])
    · rw [next]
      exact king.set _ (by simp)

end SolveChess.Entry
