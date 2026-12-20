import SolveChess.Reflect.SixthData
import SolveChess.Contact.MateTwo
import SolveChess.Replay

/-! # A non-check is the unique first move that forces mate within two moves -/

namespace SolveChess.Reflect.Split.Develop.QuietSixth

open Square Horizon Frozen Finish.SixthSole

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000
set_option Elab.async false

/-- Refute a proposed mate in two by exhibiting a legal escape
    after which every possible next move fails to mate. -/
def escapes (c : Color) (p : Position) (d : Move) : Bool :=
  let q := applyMove p d
  (fastLegalMoves q).any fun a =>
    let r := applyMove q a
    (fastLegalMoves r).all fun m => !Replay.mateB c (applyMove r m)

def otherMoves (c : Color) (p : Position) (push : Move) : Bool :=
  (fastLegalMoves p).all fun d => d == push || escapes c p d

def Result (c : Color) (p : Position) (push finish : Move) : Prop :=
  let q := applyMove p push
  IsLegalMove p push ∧ ¬ InCheck q.board q.sideToMove ∧
  (fastLegalMoves q).length = 21 ∧
  (∀ a, IsLegalMove q a → IsLegalMove (applyMove q a) finish ∧
    Mate c (applyMove (applyMove q a) finish)) ∧
  ∀ d, IsLegalMove p d → d ≠ push →
    ∃ a, IsLegalMove (applyMove p d) a ∧
      ∀ m, IsLegalMove (applyMove (applyMove p d) a) m →
        ¬ Mate c (applyMove (applyMove (applyMove p d) a) m)

def works (c : Color) (p : Position) (push finish : Move) : Bool :=
  let q := applyMove p push
  okMove p push && !Fast.fastInCheck q.board q.sideToMove &&
    (fastLegalMoves q).length == 21 && Contact.finishes c q finish

theorem sound {c : Color} {p : Position} {push finish : Move}
    (win : works c p push finish = true) (no : otherMoves c p push = true) :
    Result c p push finish := by
  simp only [works, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Fast.fastInCheck_iff, beq_iff_eq] at win
  obtain ⟨⟨⟨leg, quiet⟩, count⟩, all⟩ := win
  refine ⟨Contact.legal_ok leg, quiet, count, Contact.finishes_all all, ?_⟩
  simp only [otherMoves, escapes, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, Replay.mateB_iff, mem_fastLegalMoves_iff] at no
  exact fun d h ne => (no d h).resolve_left ne

def direct := (endOf plan1.direct.dropLast).position
def other := (endOf plan1.split.dropLast).position
def push : Move := ⟨b7,b5,none⟩
def finish : Move := ⟨g8,f6,none⟩

theorem black : Result .black direct push finish :=
  sound (by decide +kernel) (by decide +kernel)

theorem white : Result .white other (move push) (move finish) :=
  sound (by decide +kernel) (by decide +kernel)

end SolveChess.Reflect.Split.Develop.QuietSixth
