import SolveChess.Reflect.QueenSound
import SolveChess.Reflect.Reuse

/-! # Audit both histories of a list of requests

A defense that works at every history can use a repeated position.
To transfer a strategy proved on just one history we require a
separate check that neither history repeats any key.
-/

namespace SolveChess.Reflect.Split.Develop.Reuse

open Bounds Horizon OpeningCertificate OpeningReplay Frozen

def unique (s : GameState) := decide (s.history.map Replay.keyCode).Nodup

theorem once_of_unique {s : GameState} (ok : unique s = true) : once s = true := by
  have distinct : (s.history.map Replay.keyCode).Nodup := of_decide_eq_true ok
  have one : s.history.Nodup :=
    List.Pairwise.of_map Replay.keyCode (fun _ _ ne eq => ne (congrArg _ eq)) distinct
  apply List.all_eq_true.mpr
  intro k _
  have same : sameKey k = fun q => q == k := by
    funext q
    exact Bool.eq_iff_iff.mpr (by rw [sameKey_iff, beq_iff_eq, eq_comm])
  have few : s.history.count k < 2 := by rw [one.count]; split <;> decide
  simp only [same, decide_eq_true_eq]
  simpa only [List.count_eq_countP, List.countP_eq_length_filter] using few

def pair (e : Entry) (m : Move) (ms : List Move) : Bool :=
  let a := directLine 4 m ms
  let b := splitLine 4 m ms
  let s := endOf a
  let t := endOf b
  Queen.legalFast initialState a && unique s && s.halfMoveClock == e.bound &&
    sameKey (positionKey s.position) (positionKey e.position) &&
    Queen.legalFast initialState b && unique t && t.halfMoveClock == e.bound &&
    sameKey (positionKey (Reflect.pos t.position)) (positionKey e.position)

theorem paired {e : Entry} {m : Move} {ms : List Move} (ok : pair e m ms = true) :
    pairOK 4 e m ms = true := by
  simp only [pair, pairOK, Bool.and_eq_true] at *
  obtain ⟨⟨⟨⟨⟨⟨⟨pa, sa⟩, ca⟩, ka⟩, pb⟩, sb⟩, cb⟩, kb⟩ := ok
  exact ⟨⟨⟨⟨⟨⟨⟨Queen.fast_prefix pa, once_of_unique sa⟩, ca⟩, ka⟩,
    Queen.fast_prefix pb⟩, once_of_unique sb⟩, cb⟩, kb⟩

/-- Either real opening history suffices for the exact bound at this request. -/
theorem paidAtPair {e : Entry} {a : Move} {ms : List Move} (ok : pair e a ms = true)
    (either : (∃ g, ForcesAtLeastDraw .black g (endOf (directLine 4 a ms))) ∨
      (∃ g, ForcesAtLeastDraw .white g (endOf (splitLine 4 a ms)))) :
    cutoff .white e.position ≤ e.bound := by
  apply Nat.le_of_not_gt
  intro lt
  have small := Nat.lt_of_lt_of_le lt (cutoff_le .white e.position)
  obtain ⟨_, directWin, _, splitWin⟩ := pair_wins (paired ok) ((cutoff_iff small).mpr lt)
  rcases either with ⟨_, hold⟩ | ⟨_, hold⟩
  · exact cannot_win (c := .white) hold (Frozen.test_iff.mpr directWin)
  · exact cannot_win (c := .black) hold (Frozen.test_iff.mpr splitWin)

/-- Compose the opening with any sequence of checked reductions.
    At its last table, each defense can use either actual history. -/
def afterReduction {rows grants dst : Table} {prior : Defense}
    (start : roots 4 rows = true)
    (book : Responses.check prior rows grants = true)
    (chain : Responses.Reduction grants dst)
    (safe : ∀ e ∈ dst.entries, ∃ a ms, pair e a ms = true ∧
      ((∃ g, ForcesAtLeastDraw .black g (endOf (directLine 4 a ms))) ∨
       (∃ g, ForcesAtLeastDraw .white g (endOf (splitLine 4 a ms))))) : WeakSolution := by
  let exactBound : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
  refine Responses.closeAfter start prior exactBound book chain ?_
  apply List.all_eq_true.mpr
  intro e mem
  apply decide_eq_true
  obtain ⟨a, ms, ok, either⟩ := safe e (Array.mem_toList_iff.mp mem)
  exact paidAtPair ok either

/-- The provider can choose a different strategy and a different move
    order for every request. Local continuations can contain cycles.
    The only hypotheses on the book are the three tests in the replay. -/
def fromPairs {rows grants dst : Table} {prior : Defense}
    (start : roots 4 rows = true)
    (book : Responses.check prior rows grants = true)
    (providers : grants.entries.toList.all (hit dst) = true)
    (safe : ∀ e ∈ dst.entries, ∃ a ms, pair e a ms = true ∧
      ((∃ g, ForcesAtLeastDraw .black g (endOf (directLine 4 a ms))) ∨
       (∃ g, ForcesAtLeastDraw .white g (endOf (splitLine 4 a ms))))) : WeakSolution :=
  afterReduction start book (transfer providers) safe

end SolveChess.Reflect.Split.Develop.Reuse
