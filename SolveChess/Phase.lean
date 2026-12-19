import SolveChess.FrozenPlay

/-! # The opening as a family of bounded games

One phase ends at the next pawn move or capture, or after 100 plies.
A predicate on reset destinations specifies which exits count as wins.
We characterize the sets of starting positions that suffice to prove
or refute a forced win. These are propositions, not extracted policies.
-/

namespace SolveChess.Phase

open Frozen

/-- The win query at a reset, still using the opening's empty blocked set. -/
def Win (c : Color) (p : Position) : Prop := wins (fun _ => false) c p 0 = true

/-- With no plies left only checkmate counts. On a reset the next phase
    adjudicates the destination, including any terminal result there. -/
def phase (c : Color) (exit : Position → Prop) : Nat → Position → Prop
  | 0, p => Mate c p
  | n + 1, p =>
    let good := fun m =>
      let q := applyMove p m
      if resetsHalfMoveClock p m then exit q else phase c exit n q
    Mate c p ∨ HasLegalMove p ∧ ¬ OnlyNonAdjacentKings p.board ∧
      (if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ good m
       else ∀ m, IsLegalMove p m → good m)

private theorem exact_remaining (c : Color) (n k : Nat) (p : Position) (sum : n + k = 100) :
    phase c (Win c) n p ↔
      if n = 0 then Mate c p else wins (fun _ => false) c p k = true := by
  induction n generalizing p k with
  | zero => simp only [phase, if_true]
  | succ n ih =>
    have step (m : Move) :
        (if resetsHalfMoveClock p m then Win c (applyMove p m)
         else phase c (Win c) n (applyMove p m)) ↔ Good (fun _ => false) c p k m := by
      by_cases h : resetsHalfMoveClock p m = true
      · simp only [h, if_true, Win, Good, tick, show 0 < 100 by decide, and_self]
      · rw [if_neg h, ih (k + 1) _ (by omega)]
        simp [Good, tick, h]
        split <;> split <;> first | rfl | omega
    rw [phase, if_neg (Nat.succ_ne_zero _), wins_spec]
    simp only [step, show k < 150 by omega, show k < 100 by omega, or_true, true_and]

theorem exact_phase (c : Color) (p : Position) : phase c (Win c) 100 p ↔ Win c p := by
  simpa only [if_neg (by decide : ¬ (100 : Nat) = 0), Win] using
    exact_remaining c 100 0 p rfl

/-- A legal step never increases potential. A reset costs at least one unit. -/
theorem potential {p : Position} {m : Move} (hm : IsLegalMove p m) :
    boardPotential (applyMove p m).board ≤ boardPotential p.board ∧
    (resetsHalfMoveClock p m = true →
      boardPotential (applyMove p m).board < boardPotential p.board) := by
  have h := stateMeasure_lt_of_legalMove (s := ⟨p, 0, []⟩) (show 0 < 150 by decide) hm
  by_cases hr : resetsHalfMoveClock p m = true <;>
    simp [stateMeasure, stepState, hr] at h ⊢ <;> omega

/-- It suffices to compare exit predicates on strictly smaller boards
    in the potential order. No assumptions about other exits are needed. -/
theorem mono {c : Color} {A B : Position → Prop} {n : Nat} {p : Position}
    (le : ∀ q : Position, boardPotential q.board < boardPotential p.board → A q → B q)
    (h : phase c A n p) : phase c B n p := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    have step (m : Move) (hm : IsLegalMove p m) :
        (if resetsHalfMoveClock p m then A (applyMove p m) else phase c A n (applyMove p m)) →
        (if resetsHalfMoveClock p m then B (applyMove p m) else phase c B n (applyMove p m)) := by
      split
      · exact le _ ((potential hm).2 ‹_›)
      · exact ih (fun q hq => le q (Nat.lt_of_lt_of_le hq (potential hm).1))
    rw [phase] at h ⊢
    dsimp only at h ⊢
    rcases h with mate | ⟨moves, pieces, next⟩
    · exact .inl mate
    refine .inr ⟨moves, pieces, ?_⟩
    by_cases turn : p.sideToMove = c <;> simp only [turn, ↓reduceIte] at next ⊢
    · obtain ⟨m, hm, ha⟩ := next
      exact ⟨m, hm, step m hm ha⟩
    · exact fun m hm => step m hm (next m hm)

/-- Membership proves a win if every covered start can force mate or
    another covered start within its phase. -/
def AttackCover (c : Color) (p : Position) : Prop :=
  ∃ S : Position → Prop, S p ∧ ∀ q, S q → phase c S 100 q

/-- Here c is still the attacker. Count every exit outside the defense
    as an attacking success, even if the exit's value is unknown. -/
def DefenseCover (c : Color) (p : Position) : Prop :=
  ∃ S : Position → Prop, S p ∧ ∀ q, S q → ¬ phase c (fun r => ¬ S r) 100 q

theorem attack_sound {c : Color} {S : Position → Prop}
    (closed : ∀ q, S q → phase c S 100 q) (p : Position) (hp : S p) : Win c p :=
  (exact_phase c p).mp (mono (fun q _hq h => attack_sound closed q h) (closed p hp))
termination_by boardPotential p.board

theorem defense_sound {c : Color} {S : Position → Prop}
    (closed : ∀ q, S q → ¬ phase c (fun r => ¬ S r) 100 q) (p : Position) (hp : S p) :
    ¬ Win c p := by
  intro win
  apply closed p hp
  exact mono (fun q _hq w s => defense_sound closed q s w) ((exact_phase c p).mpr win)
termination_by boardPotential p.board

theorem attack_iff (c : Color) (p : Position) : AttackCover c p ↔ Win c p := by
  constructor
  · rintro ⟨_, hp, closed⟩
    exact attack_sound closed p hp
  · exact fun w => ⟨Win c, w, fun q => (exact_phase c q).mpr⟩

theorem defense_iff (c : Color) (p : Position) : DefenseCover c p ↔ ¬ Win c p := by
  constructor
  · rintro ⟨_, hp, closed⟩
    exact defense_sound closed p hp
  · intro no
    refine ⟨fun q => ¬ Win c q, no, fun q h lose => h ((exact_phase c q).mp ?_)⟩
    exact mono (fun _ _ => Classical.byContradiction) lose

theorem opening_win (c : Color) :
    AttackCover c initialPosition ↔ ∃ f, ForcesWin c f initialState :=
  (attack_iff c _).trans (opening c)

theorem opening_defense (c : Color) :
    DefenseCover c initialPosition ↔ ∃ f, ForcesAtLeastDraw c.opponent f initialState := by
  rw [defense_iff, Win, opening, ← test_iff]
  constructor
  · exact fun no => ⟨_, refute_win no⟩
  · rintro ⟨f, safe⟩ win
    have w := attack_wins win
    cases c with
    | white =>
      obtain ⟨o, _, a, d⟩ := guarantees_vs_guarantees w safe
      rcases d with d | d <;> cases a <;> contradiction
    | black =>
      obtain ⟨o, _, d, a⟩ := guarantees_vs_guarantees safe w
      rcases d with d | d <;> cases a <;> contradiction

theorem opening_draw : HasValue initialState .draw ↔
    DefenseCover .black initialPosition ∧ DefenseCover .white initialPosition := by
  rw [opening_defense, opening_defense]
  rfl

end SolveChess.Phase
