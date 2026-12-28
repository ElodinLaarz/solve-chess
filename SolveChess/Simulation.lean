import SolveChess.Defense
import SolveChess.BoundRules

/-! # Carry a defense over from a harder game

A model replaces positions by simpler states. It may give the attacker more
options than chess does. If the defender is safe against all of them and
every reply translates back into a legal move, the defense holds in chess.

The model must also answer whenever the defender can move in chess. If
it forgot a legal move it could take a lost position for stalemate, as
`checks/SimulationTrap.lean` shows. That duty is separate from the duty to
translate the replies it does have.
-/

namespace SolveChess

open Bounds Frozen

/-- A harder game for the defender `d` with states `A`. -/
structure Harder (d : Color) (A : Type) where
  /-- The state of a position, if the model describes it. -/
  encode : Position → Option A
  turn : A → Color
  /-- The states the defense stays in. -/
  safe : A → Bool
  /-- What the attacker may do in the model. This may exceed chess. -/
  attacks : A → A → Prop
  /-- Whether the defender has a reply ready. -/
  ready : A → Bool
  /-- The reply as a chess move. -/
  play : Position → Move
  turn_eq : ∀ {p a}, encode p = some a → turn a = p.sideToMove
  /-- No safe state hides a checkmate. -/
  not_mated : ∀ {p a}, encode p = some a → safe a = true → p.sideToMove = d → ¬ IsCheckmate p
  /-- Every legal attack appears in the model. -/
  covers : ∀ {p a m}, encode p = some a → safe a = true → p.sideToMove ≠ d → IsLegalMove p m →
    ∃ a', encode (applyMove p m) = some a' ∧ attacks a a'
  /-- **Every** attack of the model keeps the state safe. -/
  holds : ∀ {a a'}, safe a = true → turn a ≠ d → attacks a a' → safe a' = true
  /-- A defender who can move in chess has a reply in the model. -/
  mobile : ∀ {p a}, encode p = some a → safe a = true → p.sideToMove = d → HasLegalMove p →
    ready a = true
  /-- A ready reply is legal in chess and leads to a safe state. -/
  replies : ∀ {p a}, encode p = some a → safe a = true → p.sideToMove = d → ready a = true →
    HasLegalMove p → IsLegalMove p (play p) ∧
      ∃ a', encode (applyMove p (play p)) = some a' ∧ safe a' = true

namespace Harder

variable {d : Color} {A : Type} (M : Harder d A)

/-- The positions the defense covers. -/
def inside (p : Position) : Bool := (M.encode p).any M.safe

theorem inside_iff {p : Position} :
    M.inside p = true ↔ ∃ a, M.encode p = some a ∧ M.safe a = true := by
  unfold inside; cases M.encode p <;> simp

theorem attack_inside {p : Position} {m : Move} (h : M.inside p = true)
    (turn : p.sideToMove ≠ d) (leg : IsLegalMove p m) : M.inside (applyMove p m) = true := by
  obtain ⟨a, enc, safe⟩ := M.inside_iff.mp h
  obtain ⟨a', enc', att⟩ := M.covers enc safe turn leg
  exact M.inside_iff.mpr ⟨a', enc', M.holds safe (by rw [M.turn_eq enc]; exact turn) att⟩

theorem reply_inside {p : Position} (h : M.inside p = true) (turn : p.sideToMove = d)
    (can : HasLegalMove p) :
    IsLegalMove p (M.play p) ∧ M.inside (applyMove p (M.play p)) = true := by
  obtain ⟨a, enc, safe⟩ := M.inside_iff.mp h
  obtain ⟨leg, a', enc', safe'⟩ := M.replies enc safe turn (M.mobile enc safe turn can) can
  exact ⟨leg, M.inside_iff.mpr ⟨a', enc', safe'⟩⟩

theorem inside_not_mated {p : Position} (h : M.inside p = true) (turn : p.sideToMove = d) :
    ¬ IsCheckmate p := by
  obtain ⟨a, enc, safe⟩ := M.inside_iff.mp h
  exact M.not_mated enc safe turn

/-- **Transfer.** A defense of the harder game never loses in chess, at any
    clock and after any history. -/
theorem defends (s : GameState) (h : M.inside s.position = true) :
    ForcesAtLeastDraw d (fun t => .move (M.play t.position)) s :=
  .of_invariant (fun p => M.inside p = true) M.play
    (fun _ h turn => M.inside_not_mated h turn)
    (fun _ h turn can => (M.reply_inside h turn can).imp_right .inl)
    (fun _ h turn _ leg => .inl (M.attack_inside h turn leg)) s h

/-- The same defense as an upper bound, to use beside tables and cells. For
    an executable strategy restate it without the model, which holds proofs. -/
def bound (p : Position) : Nat := bif M.inside p then 0 else 150

theorem bound_ok (p : Position) : UpperOK noKeys d.opponent M.bound p := by
  by_cases h : M.inside p = true
  · have next {m : Move} (_ : IsLegalMove p m) (i : M.inside (applyMove p m) = true) :
        Stops noKeys d.opponent M.bound p m := by
      have zero : M.bound (applyMove p m) = 0 := by simp [bound, i]
      refine ⟨.inr ?_, fun mate => ?_⟩
      · split
        · exact zero
        · exact .inr (by rw [zero]; exact Nat.zero_le _)
      · have turn : (applyMove p m).sideToMove = d := by
          have := mate.2
          cases e : (applyMove p m).sideToMove <;> cases d <;> simp_all [Color.opponent]
        exact M.inside_not_mated i turn mate.1
    by_cases can : HasLegalMove p
    · refine .inr (.inr (.inr (.inr ?_)))
      by_cases turn : p.sideToMove = d
      · rw [if_neg (by rw [turn]; cases d <;> decide)]
        obtain ⟨leg, i⟩ := M.reply_inside h turn can
        exact ⟨_, leg, next leg i⟩
      · rw [if_pos (by cases e : p.sideToMove <;> cases d <;> simp_all [Color.opponent])]
        exact fun m leg => next leg (M.attack_inside h turn leg)
    · exact .inr (.inr (.inl can))
  · exact .inl (by simp [bound, h])

/-! ## Models that cannot exist

Each statement rules out one mistake in every model at once. -/

/-- A model that has no reply ready must not call a movable position safe. -/
theorem no_false_stalemate {p : Position} {a : A} (enc : M.encode p = some a)
    (turn : p.sideToMove = d) (can : HasLegalMove p) (none_ : M.ready a = false) :
    M.safe a = false := by
  cases s : M.safe a with
  | false => rfl
  | true => rw [M.mobile enc s turn can] at none_; cases none_

theorem no_hidden_mate {p : Position} {a : A} (enc : M.encode p = some a)
    (turn : p.sideToMove = d) (mate : IsCheckmate p) : M.safe a = false := by
  cases s : M.safe a with
  | false => rfl
  | true => exact (M.not_mated enc s turn mate).elim

/-- An attack that leaves the model, a missed capture for instance, spoils
    every state it starts from. -/
theorem no_missing_attack {p : Position} {a : A} {m : Move} (enc : M.encode p = some a)
    (turn : p.sideToMove ≠ d) (leg : IsLegalMove p m)
    (out : M.encode (applyMove p m) = none) : M.safe a = false := by
  cases s : M.safe a with
  | false => rfl
  | true =>
    obtain ⟨_, enc', -⟩ := M.covers enc s turn leg
    rw [out] at enc'; cases enc'

/-- A lost position has no safe state in any model. -/
theorem no_forced_loss {s : GameState} {f : Strategy d.opponent}
    (win : ForcesWin d.opponent f s) : M.inside s.position = false := by
  cases h : M.inside s.position with
  | false => rfl
  | true =>
    have hold := M.defends s h
    cases d with
    | white =>
      obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees hold win
      rcases w with e | e <;> cases b.symm.trans e
    | black =>
      obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees win hold
      rcases b with e | e <;> cases w.symm.trans e

end Harder

end SolveChess
