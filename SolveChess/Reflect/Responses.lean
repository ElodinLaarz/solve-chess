import SolveChess.Reflect.FinishFirst
import SolveChess.Reflect.Ranked
import SolveChess.Reflect.Share

/-! # Ask for a defense after the next attack

Two attacks can leave the same defender on move at different clocks.
A single request at the earlier clock is sufficient. The outstanding
requests can also be answered by a checked library.
-/

namespace SolveChess.Reflect.Split.Develop.Responses

open Bounds Frozen Horizon OpeningReplay

variable {exits requests home : Table} {prior d : Defense}

/-- Never accept a bound on a terminal position as a way out of mate. -/
def check (prior : Defense) (exits requests : Table) : Bool :=
  exits.entries.toList.all fun e =>
    exits.shows e &&
    (decide (prior.bound e.position ≤ e.bound) ||
     (e.position.sideToMove == .white &&
      (fastLegalMoves e.position).all fun a =>
        let p := applyMove e.position a
        let k := tick e.position e.bound a
        !Replay.mateB .white p && (Replies.listed requests p k || decide (prior.bound p ≤ k))))

private theorem enough {p : Position} {k : Nat} (done : answers d.bound requests = true)
    (hit : Replies.listed requests p k = true) : d.bound p ≤ k := by
  obtain ⟨n, found, le⟩ := Replies.listed_iff.mp hit
  obtain ⟨e, mem, eq, bound⟩ := Table.find?_mem found
  rw [← d.respects _ _ eq]
  exact Nat.le_trans
    (of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr mem))) (bound ▸ le)

theorem works (ok : check prior exits requests = true) (done : answers d.bound requests = true) :
    exits.checkUpperWith noKeys .white (merge prior d).bound = true := by
  apply List.all_eq_true.mpr
  intro e mem
  obtain ⟨found, hit⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok e mem)
  refine (Bool.and_eq_true _ _).mpr ⟨found, decide_eq_true ?_⟩
  let both := merge prior d
  have get : exits.upper e.position = e.bound := by
    simp [Table.upper, Table.shows_iff.mp found]
  by_cases old : both.bound e.position ≤ e.bound
  · refine upperOK_mono (hi := both.bound) ?_ (fun _ => Nat.min_le_right _ _) (both.valid _)
    rw [Table.upperWith, get]
    exact Nat.min_eq_right old
  have same : exits.upperWith both.bound e.position = e.bound := by
    simp [Table.upperWith, get, Nat.min_eq_left (Nat.le_of_not_ge old)]
  have fresh : ¬prior.bound e.position ≤ e.bound :=
    fun h => old (Nat.le_trans (Nat.min_le_left _ _) h)
  simp only [fresh, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, mem_fastLegalMoves_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Replay.mateB_iff] at hit
  refine .inr (.inr (.inr (.inr ?_)))
  rw [if_pos hit.1]
  intro a leg
  obtain ⟨safe, paid⟩ := hit.2 a leg
  have le : exits.upperWith both.bound (applyMove e.position a) ≤ tick e.position e.bound a := by
    apply Nat.le_trans (Nat.min_le_right _ _)
    rcases paid with req | base
    · exact Nat.le_trans (Nat.min_le_right _ _) (enough done req)
    exact Nat.le_trans (Nat.min_le_left _ _) base
  refine ⟨.inr ?_, safe⟩
  rw [same]
  unfold tick at le
  split at le <;> rename_i reset
  · rw [if_pos reset]
    exact Nat.eq_zero_of_le_zero le
  rw [if_neg reset]
  exact .inr le

def extend (prior d : Defense) (ok : check prior exits requests = true)
    (done : answers d.bound requests = true) : Defense where
  bound := exits.upperWith (merge prior d).bound
  respects := Table.upperWith_respects (merge prior d).respects
  valid := Table.upper_ok_with (merge prior d).valid (merge prior d).respects (works ok done)

theorem restores (ok : check prior exits requests = true) (done : answers d.bound requests = true) :
    answers (extend prior d ok done).bound exits = true := by
  apply List.all_eq_true.mpr
  intro e mem
  apply decide_eq_true
  exact Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_of_eq (Table.upper_entry_with (works ok done) (Array.mem_toList_iff.mp mem)))

def finish {f : Fin 8} {idx : Share.Index} (start : roots f home = true)
    (book : Share.check home exits idx = true)
    (prior d : Defense) (ok : check prior exits requests = true)
    (done : answers d.bound requests = true) : WeakSolution :=
  Share.solve start book (extend prior d ok done) (restores ok done)

/-- Both players start before the checking move. The ranked player
    then follows a strictly improving label to mate. -/
theorem win {x : Finish.Case} (ok : x.check = true) :
    Finish.Guard.Starts x.direct .black (Finish.Ranked.black [x]) (2*x.depth) ∧
    Finish.Guard.Starts x.split .white (Finish.Ranked.white [x]) (2*x.depth) := by
  have all : [x].all Finish.Case.check = true := by simp [ok]
  have both := Finish.Ranked.both all (List.mem_singleton_self x)
  exact Finish.Guard.enterChecked ok both.1.2 both.2.2

end SolveChess.Reflect.Split.Develop.Responses
