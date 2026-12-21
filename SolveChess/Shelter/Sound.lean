import SolveChess.Shelter.Play
import SolveChess.Shelter.Test
import SolveChess.Horizon.Extend

/-! # Switching policies at a checked opening frontier -/

namespace SolveChess.Shelter

open Horizon OpeningCertificate

variable {c : Color} {p : Position} {m : Move} {b : Board} {n : Nat} {s : GameState}

theorem matches_iff : matchesBoard c b = true ↔ Fits c b (ready c) ∧ Located c b := by
  simp only [matchesBoard, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    exact ⟨fun u => (h u (Square.mem_all u)).1,
      fun u eq => (h u (Square.mem_all u)).2.resolve_right (fun ne => ne eq)⟩
  · rintro ⟨fit, loc⟩ u _
    refine ⟨fit u, ?_⟩
    by_cases eq : u = home c
    · exact .inl eq
    · exact .inr fun king => eq (loc u king)

theorem preserves_sound (side : p.sideToMove = c) (ep : p.enPassant = none)
    (readyNow : matchesBoard c p.board = true) (keep : preserves c p m = true)
    (legal : IsLegalMove p m) : matchesBoard c (applyMove p m).board = true := by
  obtain ⟨fit, loc⟩ := matches_iff.mp readyNow
  apply matches_iff.mpr
  by_cases special : IsCastleMove p m
  · apply castle fit loc side special
    intro u rank
    have all : ∀ z ∈ Square.all, z.rank = pawnPromoRank c.opponent → ready c z = .free := by
      cases c <;> decide +kernel
    exact all u (Square.mem_all u) rank
  obtain ⟨k, src⟩ := source side legal
  rw [ordinary side ep legal src special]
  refine ⟨(fit.erase (eraseReady _ _) src).set ?_,
    (loc.set _ (by simp)).set _ (by simp)⟩
  cases eq : ready c m.toSq <;> simp [preserves, eq, src] at keep <;> first | rfl | exact keep

theorem third_sound (ok : third c p = true) :
    p.sideToMove = c ∧ Holds c (reply c) 3 p := by
  simp only [third, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at ok
  refine ⟨ok.1, ?_⟩
  rw [Holds, if_pos ok.1]
  intro m legal
  rcases ok.2 m (attacks_complete legal) with ⟨⟨ep, readyNow⟩, keep⟩ | slow
  · have matchesAfter := preserves_sound ok.1 ep readyNow keep legal
    obtain ⟨fit, loc⟩ := matches_iff.mp matchesAfter
    have turn : (applyMove p m).sideToMove = c.opponent := by simp [applyMove, ok.1]
    have h := defend fit loc turn
    have ne : (applyMove p m).sideToMove ≠ c := by simp [turn]
    rw [Holds, if_neg ne] at h ⊢
    rw [show reply c (applyMove p m) = flank c by simp [reply, matchesAfter]]
    have next : (applyMove (applyMove p m) (flank c)).sideToMove = c := by
      simp [applyMove, ok.1]
    refine ⟨h.1, ?_⟩
    have tail := h.2
    rw [Holds, if_pos next] at tail ⊢
    exact tail
  · exact sound slow

private theorem start_legal (ok : okMove p (start p) = true) : IsLegalMove p (start p) := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff] at ok
  exact ok

theorem earlier (ok : route c n p = true) : Holds c start n p := by
  induction n generalizing p with
  | zero => exact (third_sound ok).2.notMate
  | succ n ih =>
    rw [route] at ok
    rw [Holds]
    split at ok <;> rename_i side
    · rw [if_pos side]
      exact fun _ legal => ih (List.all_eq_true.mp ok _ (attacks_complete legal))
    · rw [if_neg side]
      obtain ⟨move, tail⟩ := (Bool.and_eq_true _ _).mp ok
      exact ⟨start_legal move, ih tail⟩

/-- Every ongoing endpoint after the first policy is covered by the
    second policy for three more plies. -/
theorem later (ok : route c n s.position = true) :
    AtCut c start n s (fun t => t.position.sideToMove = c ∧ Holds c (reply c) 3 t.position) := by
  intro ms len path keeps live
  induction ms generalizing n s with
  | nil =>
    cases len
    exact third_sound ok
  | cons m ms ih =>
    cases len
    obtain ⟨⟨_, legal⟩, rest⟩ := path
    obtain ⟨move, tail⟩ := keeps
    rw [List.length_cons, route] at ok
    refine ih ?_ rfl rest tail live
    split at ok
    · exact List.all_eq_true.mp ok _ (attacks_complete legal)
    · rename_i side
      have eq : start s.position = m := Action.move.inj (move (opponent side))
      rw [← eq]
      exact ((Bool.and_eq_true _ _).mp ok).2

theorem excludes {f : Strategy c} {k : Nat} (ok : route c n s.position = true)
    (limit : k ≤ n + 4) : ¬ ForcesBy c f s k := by
  intro win
  obtain ⟨ms, len, legal, allowed, keeps, live, _⟩ := (earlier ok).continuation win.1
  obtain ⟨side, hold⟩ := later ok ms len legal keeps live
  exact hold.excludes_next (s := ms.foldl stepState s) (k := k - ms.length) (f := f)
    (by simp [turnAfter, side]) (by omega) (win.restrictTo legal allowed)

end SolveChess.Shelter
