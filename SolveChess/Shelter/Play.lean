import SolveChess.Shelter.Motion
import SolveChess.Shelter.Reply

/-! # No mate in one against the shelter

All moves are covered, including discoveries. For a checking capture
the reply has to be legal on the actual resulting board. For the
remaining moves the mask rules out check itself.
-/

namespace SolveChess.Shelter

open Horizon Frozen

variable {p : Position} {m : Move} {c : Color}

private theorem far (c : Color) (s : Square) (rank : s.rank = pawnPromoRank c.opponent) :
    shelter c s = .free := by
  have all : ∀ u ∈ Square.all, u.rank = pawnPromoRank c.opponent → shelter c u = .free := by
    cases c <;> decide +kernel
  exact all _ (Square.mem_all _) rank

theorem noMateInOne (fit : Fits c p.board (shelter c)) (loc : Located c p.board)
    (side : p.sideToMove = c) (ep : p.enPassant = none) (legal : IsLegalMove p m) :
    ¬ Mate c (applyMove p m) := by
  have turn : (applyMove p m).sideToMove = c.opponent := by simp [applyMove, side]
  by_cases special : IsCastleMove p m
  · obtain ⟨after, king⟩ := castle fit loc side special (far c)
    intro mate
    exact after.safe king (sheltered c) (turn ▸ mate.1.1)
  obtain ⟨k, src⟩ := source side legal
  have update := ordinary side ep legal src special
  have rest := fit.erase (eraseShelter c _) src
  have king := loc.set m.fromSq (a := none) (by simp)
  have stays : Located c (applyMove p m).board := by
    rw [update]
    exact king.set _ (by simp)
  have ok := checked c m.toSq
  unfold verified at ok
  dsimp only at ok
  cases action : answer c m.toSq with
  | ignore =>
    rw [action] at ok
    have fits : Fits c (applyMove p m).board (relax (shelter c) m.toSq) := by
      rw [update]
      intro s
      by_cases eq : s = m.toSq
      · simp [relax, eq, Cell.accepts]
      · simpa only [relax, if_neg eq, Board.set_ne _ _ eq] using rest s
    intro mate
    exact fits.safe stays ok (turn ▸ mate.1.1)
  | king =>
    simp only [action, decide_eq_true_eq] at ok
    have target := legal.1.2.1
    simp [fit.fixed ok] at target
  | jump =>
    simp only [action, Bool.and_eq_true, decide_eq_true_eq] at ok
    have occupied : p.board m.toSq ≠ none := by
      rcases ok.1.1 with q | bishop
      · simp [fit.fixed q]
      · simp [fit.fixed bishop]
    obtain ⟨hit, prom⟩ := capture side legal src occupied
    have knight := fit.onlyKnight ok.1.2 src hit
    rw [show arrival m k = .knight by simp [arrival, prom knight, knight]] at update
    have fits : Fits c (applyMove p m).board (put (shelter c) m.toSq (some ⟨c, .knight⟩)) := by
      rw [update]
      exact rest.put _ _
    intro mate
    exact fits.safe stays ok.2 (turn ▸ mate.1.1)
  | take s j =>
    simp only [action, decide_eq_true_eq] at ok
    exact ok.reply rest king turn update (side ▸ legal.2)

/-- A single move supplies a bounded defense against every attack,
    without enumerating the attacking army or its legal moves. -/
theorem defend (fit : Fits c p.board (ready c)) (loc : Located c p.board)
    (side : p.sideToMove = c.opponent) : Holds c (fun _ => flank c) 2 p := by
  obtain ⟨legal, after, king, ep⟩ := flank_legal fit loc side
  have turn : (applyMove p (flank c)).sideToMove = c := by simp [applyMove, side]
  rw [Holds, if_neg (by simp [side])]
  refine ⟨legal, ?_⟩
  rw [Holds, if_pos turn]
  exact fun _ move => noMateInOne after king turn ep move

end SolveChess.Shelter
