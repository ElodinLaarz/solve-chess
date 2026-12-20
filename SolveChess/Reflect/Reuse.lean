import SolveChess.Rights
import SolveChess.Reflect.Sixth

/-! # Reuse answers to harder opening requests

Grants may depend only on retained requests. Once the grants have a
full-game defense, local replies can also depend on one another.
-/

namespace SolveChess.Reflect.Split.Develop.Reuse

open Bounds Frozen Horizon OpeningReplay

variable {dst grants rows removed : Table} {p q : Position} {k : Nat} {d : Defense}

def stronger (d : Defense) : Defense :=
  ⟨Rights.best d.bound, Rights.respects d.respects, Rights.valid d.valid⟩

def castling (dst : Table) (p : Position) (k : Nat) : Bool :=
  [(false,false), (true,false), (false,true), (true,true)].any fun (king,queen) =>
    Replies.listed dst (Rights.grant p king queen) k

theorem borrow (done : answers d.bound dst = true)
    (ok : castling dst p k = true) : (stronger d).bound p ≤ k := by
  obtain ⟨⟨a,b⟩, _, hit⟩ := List.any_eq_true.mp ok
  exact Nat.le_trans (Rights.best_le _ _ a b) (Share.paid d.respects done hit)

/-- An answer at q must yield an actual move. In particular a stalemate
    after deleting an en passant target cannot justify a transfer.
    Every possible chosen move must still work, including its clock. -/
def copies (p q : Position) (k : Nat) : Bool :=
  p.sideToMove == .black && q.sideToMove == .black && decide (k < 99) &&
    !decide (OnlyNonAdjacentKings q.board) && !(fastLegalMoves q).isEmpty &&
    (fastLegalMoves q).all fun m =>
      okMove p m && sameKey (positionKey (applyMove p m)) (positionKey (applyMove q m)) &&
        decide (tick q k m ≤ tick p k m)

theorem copy (low : d.bound q ≤ k) (ok : copies p q k = true) :
    (Responses.backup d).bound p ≤ k := by
  simp only [copies, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true, sameKey_iff] at ok
  obtain ⟨⟨⟨⟨⟨side, other⟩, early⟩, pieces⟩, has⟩, all⟩ := ok
  rcases d.valid q with big | late | stuck | bare | moves
  · omega
  · have := late.2
    omega
  · exact (stuck (Replay.some_move has)).elim
  · contradiction
  rw [if_neg (by simp [other])] at moves
  obtain ⟨m, leg, stop⟩ := moves
  obtain ⟨⟨move, eq⟩, clock⟩ := all m ((mem_fastLegalMoves_iff _ _).mpr leg)
  simp only [Responses.backup, Replies.extend, if_neg (show p.sideToMove ≠ .white by simp [side])]
  refine Nat.le_trans (Nat.min_le_left _ _) (Replies.needed_le.mpr (.inr
    ⟨m, Contact.legal_ok move, Replies.cost_le (Nat.le_trans (Nat.min_le_right _ _) ?_)⟩))
  rw [d.respects _ _ eq]
  exact Nat.le_trans (Share.follow low early stop) clock

def hit (dst : Table) (e : Entry) : Bool :=
  let q := {e.position with enPassant := none}
  castling dst e.position e.bound ||
    (castling dst q e.bound && copies e.position q e.bound)

def transfer (ok : grants.entries.toList.all (hit dst) = true) :
    Responses.Reduction grants dst := by
  intro u done
  refine ⟨Responses.backup (stronger u), List.all_eq_true.mpr ?_⟩
  intro e mem
  apply decide_eq_true
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp ok e mem) with same | via
  · have le := borrow (d := u) done same
    simp only [Responses.backup, Replies.extend]
    split <;> exact Nat.le_trans (Nat.min_le_right _ _) le
  obtain ⟨found, sim⟩ := (Bool.and_eq_true _ _).mp via
  exact copy (d := stronger u) (borrow (d := u) done found) sim

def reduce {prior : Defense} (ok : grants.entries.toList.all (hit dst) = true)
    (moves : Responses.check prior rows grants = true)
    (all : Sixth.covers removed rows grants = true) : Responses.Reduction removed dst :=
  Responses.compose (Sixth.reduce moves all) (transfer ok)

/-- It suffices to replay changed rows and the retained rows they use.
    Any other requests can pass through unchanged. -/
def keep {before after : Table} (step : Responses.Reduction removed dst)
    (split : ∀ e ∈ before.entries, e ∈ removed.entries ∨ e ∈ after.entries)
    (kept : ∀ e ∈ dst.entries, e ∈ after.entries) : Responses.Reduction before after := by
  intro u done
  have le (e : Entry) (mem : e ∈ after.entries) : u.bound e.position ≤ e.bound :=
    of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr mem))
  obtain ⟨v, ok⟩ := step u (List.all_eq_true.mpr fun e mem =>
    decide_eq_true (le _ (kept _ (Array.mem_toList_iff.mp mem))))
  refine ⟨merge u v, List.all_eq_true.mpr ?_⟩
  intro e mem
  apply decide_eq_true
  rcases split e (Array.mem_toList_iff.mp mem) with moved | retained
  · exact Nat.le_trans (Nat.min_le_right _ _)
      (of_decide_eq_true (List.all_eq_true.mp ok e (Array.mem_toList_iff.mpr moved)))
  exact Nat.le_trans (Nat.min_le_left _ _) (le e retained)

end SolveChess.Reflect.Split.Develop.Reuse
