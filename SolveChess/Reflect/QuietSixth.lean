import SolveChess.Reflect.SixthData
import SolveChess.Contact.MateTwo
import SolveChess.Replay

/-! # A non-check is the unique first move that forces mate within two moves -/

namespace SolveChess.Reflect.Split.Develop.QuietSixth

open Square Horizon Frozen Finish.SixthSole

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000
set_option Elab.async false

/-- Two king moves suffice against every alternative first move. -/
def replies (c : Color) : List Move :=
  let ms : List Move := [⟨d5,c4,none⟩, ⟨d5,c5,none⟩]
  if c = .black then ms else ms.map move

/-- Refute a proposed mate in two by exhibiting a legal escape
    after which every possible next move fails to mate. -/
def saves (c : Color) (q : Position) (a : Move) : Bool :=
  let r := applyMove q a
  okMove q a && (fastLegalMoves r).all fun m => !Replay.mateB c (applyMove r m)

def escapes (c : Color) (p : Position) (d : Move) : Bool :=
  (replies c).any (saves c (applyMove p d))

def otherMoves (c : Color) (p : Position) (push : Move) : Bool :=
  (fastLegalMoves p).all fun d => d == push || escapes c p d

def Result (c : Color) (p : Position) (push finish : Move) : Prop :=
  let q := applyMove p push
  IsLegalMove p push ∧ ¬ InCheck q.board q.sideToMove ∧
  (fastLegalMoves q).length = 21 ∧
  (∀ a, IsLegalMove q a → IsLegalMove (applyMove q a) finish ∧
    Mate c (applyMove (applyMove q a) finish)) ∧
  ∀ d, IsLegalMove p d → d ≠ push →
    ∃ a ∈ replies c, IsLegalMove (applyMove p d) a ∧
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
  simp only [otherMoves, escapes, saves, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, Replay.mateB_iff,
    mem_fastLegalMoves_iff] at no
  intro d h ne
  obtain ⟨a, mem, legal, rest⟩ := (no d h).resolve_left ne
  exact ⟨a, mem, Contact.legal_ok legal, rest⟩

def direct := (endOf plan1.direct.dropLast).position
def other := (endOf plan1.split.dropLast).position
def push : Move := ⟨b7,b5,none⟩
def finish : Move := ⟨g8,f6,none⟩

-- Release the reduction cache between groups of alternatives. The final
-- goal checks the entire remaining list even if move generation changes.
private theorem separate {xs : List Move} {f : Move → Bool} (n : Nat)
    (front : (xs.take n).all f = true)
    (rest : (xs.drop n).all f = true) : xs.all f = true := by
  rw [← List.take_append_drop n xs, List.all_append, front, rest]
  rfl

local macro "checkAlternatives" : tactic =>
  `(tactic| (
    unfold otherMoves
    iterate 9
      apply separate 4
      · as_aux_lemma => decide +kernel
    decide +kernel))

theorem black : Result .black direct push finish :=
  sound (by decide +kernel) (by checkAlternatives)

theorem white : Result .white other (move push) (move finish) :=
  sound (by decide +kernel) (by checkAlternatives)

end SolveChess.Reflect.Split.Develop.QuietSixth
