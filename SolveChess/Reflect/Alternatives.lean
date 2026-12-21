import SolveChess.Reflect.Develop
import SolveChess.Replay

/-! # Change the last reply without changing the internal rows

A legal reply back into the internal table is already covered. Otherwise
the search can offer several distinct continuation keys. Checking just
one suitable reply for each such attack suffices for the opening proof.
-/

namespace SolveChess.Reflect.Split.Develop.Alternatives

open Horizon Frozen Bounds Replay

variable {b : Book} {width : Nat} {p : Position} {k : Nat} {hi : Upper}

def returns (t : Table) (p : Position) (k : Nat) : Bool :=
  (fastLegalMoves p).any fun d => Replies.listed t (applyMove p d) (tick p k d)

def options (width : Nat) (p : Position) : Bool :=
  let ds := (fastLegalMoves p).take width
  decide (ds.length = width) && decide ((ds.map fun d => code (applyMove p d)).Nodup)

def check (b : Book) (width : Nat) : Bool :=
  roots b.file b.home && b.home.entries.toList.all fun e =>
    (fastLegalMoves e.position).all fun a =>
      let p := applyMove e.position a
      returns b.home p (tick e.position e.bound a) || options width p

theorem distinct (ok : options width p = true) :
    ∃ ds : List Move, ds.length = width ∧ (∀ d ∈ ds, IsLegalMove p d) ∧
      (ds.map fun d => positionKey (applyMove p d)).Nodup := by
  simp only [options, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨_, ok.1, fun d h => (mem_fastLegalMoves_iff _ _).mp (List.mem_of_mem_take h), ?_⟩
  exact List.pairwise_map.mpr ((List.pairwise_map.mp ok.2).imp
    (fun ne eq => ne (congrArg keyCode eq)))

def Supports (b : Book) (hi : Upper) : Prop :=
  ∀ e ∈ b.home.entries, e.position.sideToMove = .white →
    ∀ a, IsLegalMove e.position a →
      let p := applyMove e.position a
      let k := tick e.position e.bound a
      returns b.home p k ≠ true →
      ∃ d, IsLegalMove p d ∧ hi (applyMove p d) ≤ tick p k d

/-- The chosen continuation can be outside the original exit list. -/
def solve (start : roots b.file b.home = true) (r : Respects hi)
    (valid : ∀ q, UpperOK noKeys .white hi q) (done : Supports b hi) : WeakSolution := by
  refine Split.finish (Replies.respects _ _ r) (Replies.valid_of_replies r valid ?_)
    (roots_covered _ start)
  intro e mem side a legal
  let p := applyMove e.position a
  let k := tick e.position e.bound a
  suffices ∃ d, IsLegalMove p d ∧ b.home.upperWith hi (applyMove p d) ≤ tick p k d by
    obtain ⟨d, leg, enough⟩ := this
    exact ⟨⟨_, leg⟩, Replies.needed_le.mpr (.inr ⟨d, leg, Replies.cost_le enough⟩)⟩
  by_cases back : returns b.home p k = true
  · obtain ⟨d, hd, hit⟩ := List.any_eq_true.mp back
    obtain ⟨_, found, le⟩ := Replies.listed_iff.mp hit
    refine ⟨d, (mem_fastLegalMoves_iff _ _).mp hd, Nat.le_trans (Nat.min_le_left _ _) ?_⟩
    simpa only [Table.upper, found, Option.getD_some] using le
  obtain ⟨d, leg, le⟩ := done e mem side a legal back
  exact ⟨d, leg, Nat.le_trans (Nat.min_le_right _ _) le⟩

/-- A decisive result would require one attack to beat every legal
    reply at the recorded clocks, including at least width distinct
    keys. The continuation values here use empty repetition memory. -/
theorem decisive (checked : check b width = true) (out : ¬ HasValue initialState .draw) :
    ∃ e ∈ b.home.entries, e.position.sideToMove = .white ∧
      ∃ a, IsLegalMove e.position a ∧
        let p := applyMove e.position a
        let k := tick e.position e.bound a
        returns b.home p k ≠ true ∧
        (∀ d, IsLegalMove p d → wins noKeys .white (applyMove p d) (tick p k d) = true) ∧
        ∃ ds : List Move, ds.length = width ∧ (∀ d ∈ ds, IsLegalMove p d) ∧
          (ds.map fun d => positionKey (applyMove p d)).Nodup := by
  obtain ⟨start, all⟩ := (Bool.and_eq_true _ _).mp checked
  apply Classical.byContradiction
  intro no
  apply out
  refine (solve start (cutoff_congr .white) (valid_cutoff .white) ?_).hasValue
  intro e mem side a legal p k back
  have row := List.all_eq_true.mp all e (Array.mem_toList_iff.mpr mem)
  have test := List.all_eq_true.mp row a ((mem_fastLegalMoves_iff _ _).mpr legal)
  have many := distinct ((Bool.or_eq_true _ _).mp test |>.resolve_left back)
  apply Classical.byContradiction
  intro fail
  refine no ⟨e, mem, side, a, legal, back, ?_, many⟩
  intro d leg
  have gt : tick p k d < cutoff .white (applyMove p d) := Nat.lt_of_not_ge (fun h => fail ⟨d, leg, h⟩)
  exact (cutoff_iff (Nat.lt_of_lt_of_le gt (cutoff_le _ _))).mpr gt

end SolveChess.Reflect.Split.Develop.Alternatives
