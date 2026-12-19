import SolveChess.Entry.Universal
import SolveChess.Entry.Restriction

/-! # The first capture opportunity comes too late

The two attacks work even against history-dependent opponents.
Only moves before the first capture opportunity are restricted.
In particular neither premise of the conditional construction
in Entry.Play can hold for valid bounds.
-/

namespace SolveChess.Entry

open Contact Bounds Delay

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

theorem black_must_change {f : Strategy .black} (rule : Restricted .white f) :
    ¬ ForcesAtLeastDraw .black f initialState := by
  apply Failed.no_defense (ms := whiteLine) (white_attack (center .white))
    _ _ _ _ white_forced rule
  all_goals as_aux_lemma => decide +kernel

theorem white_must_change {f : Strategy .white} (rule : Restricted .black f) :
    ¬ ForcesAtLeastDraw .white f initialState := by
  apply Failed.no_defense (ms := blackLine) (black_attack (center .black))
    _ _ _ _ black_forced rule
  all_goals as_aux_lemma => decide +kernel

theorem must_change {c : Color} {f : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent f initialState) : ¬ Restricted c f := by
  cases c with
  | white => exact fun rule => black_must_change rule safe
  | black => exact fun rule => white_must_change rule safe

/-- A successful defense must make an actual early quiet move
    outside the plan, at a time when neither it nor its opponent
    has lost material. A legal reply can still deny a capture. -/
theorem must_depart {c : Color} {f : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent f initialState) :
    ∃ s m a, Played c f s ∧ s.history.length ≤ 14 ∧ Ongoing s ∧
      s.position.sideToMove = c.opponent ∧ ¬ HasCapture s.position ∧
      size c s.position.board = 16 ∧ size c.opponent s.position.board = 16 ∧
      f s = .move m ∧ IsLegalMove s.position m ∧ isCapture s.position m = false ∧
      m ≠ plan c s.position ∧ IsLegalMove (applyMove s.position m) a ∧
      ¬ HasCapture (applyMove (applyMove s.position m) a) := by
  apply Classical.byContradiction
  intro absent
  apply must_change safe
  intro s played short all live side no m legal picked
  by_cases agreed : m = plan c s.position
  · exact .inl agreed
  have facts := (all (center c)).facts
  have defenses := (facts.watch.reply side no).1
  have sum := split_count c s.position.board
  have limit := (historyCount facts.reach).1
  have full := facts.attackers
  have equal : size c.opponent s.position.board = 16 := by omega
  have quiet := Bool.eq_false_iff.mpr (fun hit => no ⟨m, legal, hit⟩)
  right
  refine pressure_iff.mpr ⟨legal, fun a reply => ?_⟩
  exact Classical.byContradiction fun miss =>
    absent ⟨s, m, a, played, short, live, side, no, full, equal,
      picked, legal, quiet, agreed, reply, miss⟩

theorem play_restricted (c : Color) (h : Hint) (hi : Upper) : Restricted c (play c h hi) := by
  intro s _ _ all _ _ no m _ pick
  have before := all h
  have none : (fastLegalMoves s.position).find? (coveredCapture hi s.position) = none := by
    apply List.find?_eq_none.mpr
    intro d mem test
    exact no ⟨_, (mem_fastLegalMoves_iff _ _).mp mem, ((Bool.and_eq_true _ _).mp test).1⟩
  simp only [play, before.facts.attackers, Nat.lt_irrefl, if_false, none, Option.getD_none] at pick
  split at pick
  · contradiction
  split at pick
  · contradiction
  have eq := Action.move.inj pick
  rw [← eq]
  unfold choose
  split
  · exact .inr (by assumption)
  · exact .inl rfl

theorem no_cover {c : Color} {h : Hint} {hi : Upper}
    (ok : ∀ p, UpperOK noKeys c hi p) : ¬ Covered c h hi := by
  intro cover
  exact must_change (defend ok cover .start) (play_restricted c h hi)

end SolveChess.Entry
