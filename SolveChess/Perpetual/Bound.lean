import SolveChess.Perpetual.Knights
import SolveChess.Horizon.Replies

/-! # Reusing a forced perpetual in an opening certificate

Use a table for the positions in the perpetual. The first exit
after a deviation is a checkmate. A position without legal moves
needs no further rows. As usual, every incoming move is separately
checked for checkmate by the attacker.
-/

namespace SolveChess.Perpetual

open Bounds Horizon Frozen

variable {inside : Position → Prop} {d : Position → Move} {t : Table}

/-- No continuation is required at a position with no legal moves.
    A zero here says nothing about who delivered mate. -/
def terminal : Upper := fun p => if (fastLegalMoves p).isEmpty then 0 else 150

theorem terminal_empty (p : Position) : (fastLegalMoves p).isEmpty = true ↔ ¬ HasLegalMove p := by
  simp only [HasLegalMove, ← mem_fastLegalMoves_iff]
  cases fastLegalMoves p <;> simp

theorem terminal_key : Respects terminal := by
  intro p q eq
  have same : (fastLegalMoves p).isEmpty = (fastLegalMoves q).isEmpty :=
    Bool.eq_iff_iff.mpr (by
      rw [terminal_empty, terminal_empty]
      simp only [HasLegalMove, isLegalMove_iff_of_positionKey_eq eq])
  simp only [terminal, same]

theorem terminal_valid (c : Color) (p : Position) : UpperOK noKeys c terminal p := by
  by_cases has : HasLegalMove p
  · left
    have no : ¬ (fastLegalMoves p).isEmpty = true := fun e => (terminal_empty p).mp e has
    rw [terminal, if_neg no]
    exact Nat.le_refl _
  exact .inr (.inr (.inl has))

structure Stored (inside : Position → Prop) (t : Table) : Prop where
  read : ∀ p, inside p → t.upper p = 0
  rows : ∀ e ∈ t.entries, inside e.position

theorem Stored.valid (h : Stored inside t) (loop : Closed inside d) (c : Color) :
    ∀ p, UpperOK noKeys c (Replies.extend c t terminal) p := by
  apply Replies.valid_of_replies terminal_key (terminal_valid c)
  intro e mem _ a leg
  have here := h.rows _ mem
  let q := applyMove e.position a
  have answer : IsLegalMove q (d q) ∧ t.upperWith terminal (applyMove q (d q)) = 0 := by
    by_cases eq : a = d e.position
    · subst a
      have next := loop.stays _ here
      exact ⟨legal (loop.checked _ next), by
        simp [Table.upperWith, q, h.read _ (loop.stays _ next)]⟩
    obtain ⟨valid, mate⟩ := punish (loop.checked _ here) leg eq
    have ends : terminal (applyMove q (d q)) = 0 := if_pos ((terminal_empty _).mpr mate.1.2)
    exact ⟨valid, by simp [Table.upperWith, ends]⟩
  refine ⟨⟨_, answer.1⟩, Replies.needed_le.mpr (.inr ⟨_, answer.1, Replies.cost_le ?_⟩)⟩
  exact Nat.le_trans (Nat.le_of_eq answer.2) (Nat.zero_le _)

theorem Stored.covers (h : Stored inside t) (loop : Closed inside d) (c : Color)
    {p : Position} (here : inside p) : Replies.extend c t terminal p = 0 := by
  unfold Replies.extend
  split
  · simp [Table.upperWith, h.read _ here]
  have hit : t.upperWith terminal (applyMove p (d p)) = 0 := by
    simp [Table.upperWith, h.read _ (loop.stays _ here)]
  have need : Replies.needed (t.upperWith terminal) p ≤ 0 :=
    Replies.needed_le.mpr (.inr ⟨_, legal (loop.checked _ here),
      Replies.cost_le (Nat.le_trans (Nat.le_of_eq hit) (Nat.zero_le _))⟩)
  omega

def Stored.add (h : Stored inside t) (loop : Closed inside d) (base : Forward.Defenses) :
    Forward.Defenses where
  bound c p := min (Replies.extend c t terminal p) (base.bound c p)
  valid c := upperOK_min (h.valid loop c) (base.valid c)
  respects := by
    intro c p q eq
    simp only [Replies.respects c t terminal_key p q eq, base.respects c p q eq]

namespace Knights

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

def table : Table :=
  .ofList [⟨first.position, 0⟩, ⟨second.position, 0⟩, ⟨third.position, 0⟩, ⟨fourth.position, 0⟩]

theorem stored : Stored Inside table where
  read := by
    intro p hp
    cases hp <;> decide +kernel
  rows := by
    intro e mem
    change e ∈ [⟨first.position, 0⟩, ⟨second.position, 0⟩, ⟨third.position, 0⟩,
      ⟨fourth.position, 0⟩].toArray at mem
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact .one
    · exact .two
    · exact .three
    · exact .four

def add := stored.add closed

theorem covered (base : Forward.Defenses) {s : GameState} (here : Inside s.position) :
    (add base).covers s = true := by
  have nm : ¬ IsCheckmate s.position := fun mate => mate.2 ⟨_, legal (closed.checked _ here)⟩
  simp only [Forward.Defenses.covers, add, Stored.add, stored.covers closed .white here,
    stored.covers closed .black here, Nat.zero_min, Nat.zero_le, nm, not_false_eq_true,
    decide_true, Bool.and_self]

end Knights

end SolveChess.Perpetual
