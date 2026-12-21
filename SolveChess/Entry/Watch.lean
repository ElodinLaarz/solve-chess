import SolveChess.Entry.Wait
import SolveChess.Contact.Policy

/-! # A defense until the first chance to capture

The defender deploys two knights and then alternates two rook
placements. Every attacking move from the formation either allows
a capture or leaves the formation intact for the next rook move.
-/

namespace SolveChess.Entry

open Shelter Horizon

variable {p : Position} {c : Color} {m : Move}

/-- The last two constructors cover the few moves before the
    formation is established. A capture opportunity ends the wait. -/
inductive Watch (c : Color) : Position → Prop where
  | formed {p : Position} {out : Bool} : p.sideToMove = c → p.enPassant = none →
      Intact c p out → Watch c p
  | take {p : Position} : p.sideToMove = c.opponent → HasCapture p → Watch c p
  | wait {p : Position} : p.sideToMove = c.opponent → 16 ≤ size c.opponent p.board →
      IsLegalMove p (plan c p) → Watch c (applyMove p (plan c p)) → Watch c p
  | approach {p : Position} : p.sideToMove = c → 16 ≤ size c.opponent p.board →
      (∀ a, IsLegalMove p a → Watch c (applyMove p a)) → Watch c p

theorem Watch.advance (ok : Watch c p) (side : p.sideToMove = c) (leg : IsLegalMove p m) :
    16 ≤ size c.opponent p.board ∧ Watch c (applyMove p m) := by
  cases ok with
  | formed _ ep intact =>
    refine ⟨intact.full, ?_⟩
    have turn : (applyMove p m).sideToMove = c.opponent := by simp [applyMove, side]
    rcases challenge intact side ep leg with still | ⟨_, _, reply, cap⟩
    · obtain ⟨legal, next, clear, fit⟩ := still.wait turn
      exact .wait turn still.full legal (.formed next clear fit)
    · exact .take turn ⟨_, reply, cap⟩
  | approach _ full moves => exact ⟨full, moves _ leg⟩
  | take turn | wait turn => simp [side] at turn

theorem Watch.reply (ok : Watch c p) (turn : p.sideToMove = c.opponent) (no : ¬ HasCapture p) :
    16 ≤ size c.opponent p.board ∧ IsLegalMove p (plan c p) ∧
    Watch c (applyMove p (plan c p)) := by
  cases ok with
  | wait _ full leg next => exact ⟨full, leg, next⟩
  | take _ hit => exact (no hit).elim
  | formed side | approach side => simp [side] at turn

theorem Watch.safe (ok : Watch c p) : ¬ Frozen.Mate c p := by
  rintro ⟨mate, win⟩
  have side : p.sideToMove = c.opponent := by simpa using congrArg Color.opponent win
  by_cases cap : HasCapture p
  · obtain ⟨m, leg, _⟩ := cap
    exact mate.2 ⟨m, leg⟩
  exact mate.2 ⟨_, (ok.reply side cap).2.1⟩

def placed (c : Color) (p : Position) : Bool :=
  p.sideToMove == c && p.enPassant.isNone &&
    Square.all.all fun t => (ranks c false t).accepts c (p.board t) &&
      (t == home c || p.board t != some ⟨c.opponent, .king⟩)

def setup (c : Color) : Nat → Position → Bool
  | 0, p => placed c p
  | n + 1, p =>
    if p.sideToMove = c then
      decide (16 ≤ size c.opponent p.board) &&
        (attacks p).all fun a => setup c n (applyMove p a)
    else
      (okMove p (plan c p) && decide (16 ≤ size c.opponent p.board) &&
        setup c n (applyMove p (plan c p))) ||
      (fastLegalMoves p).any (isCapture p)

theorem setup_sound {n : Nat} (checked : setup c n p = true) : Watch c p := by
  induction n generalizing p with
  | zero =>
    simp only [setup, placed, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at checked
    obtain ⟨⟨side, ep⟩, all⟩ := checked
    exact .formed side ep (out := false) ⟨fun u => (all u (Square.mem_all u)).1,
      fun u king => (all u (Square.mem_all u)).2.resolve_right fun ne => ne king⟩
  | succ n ih =>
    rw [setup] at checked
    split at checked <;> rename_i side
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
      exact .approach side checked.1 fun _ leg => ih (checked.2 _ (attacks_complete leg))
    · have turn := Frozen.other side
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        mem_fastLegalMoves_iff] at checked
      rcases checked with ⟨⟨leg, full⟩, next⟩ | hit
      · exact .wait turn full (Contact.legal_ok leg) (ih next)
      · exact .take turn hit

end SolveChess.Entry
