import SolveChess.Contact.Patrol

/-! # Playing up to the first capture

The defender may choose any legal capture or move that restores
the guard. A proposed move is only a preference. If it fails either
test we look for another legal reply.
-/

namespace SolveChess.Contact

open Horizon Shelter Frozen

variable {p : Position} {c : Color} {m : Move}

def matchesShape (c : Color) (b : Board) (out : Bool) : Bool :=
  Square.all.all fun u => (shape c out u).accepts c (b u) &&
    (u == home c || b u != some ⟨c.opponent, .king⟩)

def guarded (c : Color) (p : Position) : Bool :=
  p.sideToMove == c && p.enPassant.isNone &&
    (matchesShape c p.board false || matchesShape c p.board true)

theorem guarded_iff : guarded c p = true ↔ Guarded c p := by
  have shape_ok (out : Bool) : matchesShape c p.board out = true ↔
      Located c p.board ∧ Fits c p.board (shape c out) := by
    simp only [matchesShape, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne]
    constructor
    · intro h
      exact ⟨fun u eq => (h u (Square.mem_all u)).2.resolve_right (fun ne => ne eq),
        fun u => (h u (Square.mem_all u)).1⟩
    · rintro ⟨loc, fit⟩ u _
      refine ⟨fit u, ?_⟩
      by_cases eq : u = home c
      · exact .inl eq
      · exact .inr fun king => eq (loc u king)
  simp only [guarded, Guarded, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, shape_ok, Bool.exists_bool, and_assoc, and_or_left]

def good (c : Color) (p : Position) (m : Move) : Bool :=
  isCapture p m || guarded c (applyMove p m)

theorem good_iff : good c p m = true ↔ isCapture p m = true ∨ Guarded c (applyMove p m) := by
  simp only [good, Bool.or_eq_true, guarded_iff]

abbrev Hint := Position → Move

/-- The default move establishes the guard or alternates the other
    knight. An intrusion can require a different move. -/
def suggest (c : Color) : Hint := fun p =>
  if p.board (flank c).fromSq == some ⟨c.opponent, .knight⟩ then flank c
  else patrol c (p.board (wing c true) == some ⟨c.opponent, .knight⟩)

def pick (c : Color) (hint : Hint) (p : Position) : Move :=
  let proposed := hint p
  if okMove p proposed && good c p proposed then proposed
  else ((fastLegalMoves p).find? (good c p)).getD proposed

theorem legal_ok (ok : okMove p m = true) : IsLegalMove p m := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff] at ok
  exact ok

theorem CanReply.pick_spec (h : CanReply c p) (hint : Hint) :
    IsLegalMove p (pick c hint p) ∧ good c p (pick c hint p) = true := by
  unfold pick
  dsimp only
  split
  · rename_i ok
    obtain ⟨leg, fine⟩ := (Bool.and_eq_true _ _).mp ok
    exact ⟨legal_ok leg, fine⟩
  cases eq : (fastLegalMoves p).find? (good c p) with
  | none =>
    obtain ⟨a, leg, safe⟩ := h
    exact (List.find?_eq_none.mp eq _ ((mem_fastLegalMoves_iff _ _).mpr leg)
      (good_iff.mpr safe)).elim
  | some d => exact ⟨(mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some eq),
      List.find?_some eq⟩

/-- On the attacking turn require safety even for the first capture.
    On the defending turn require at least one usable move. -/
def Active (c : Color) (p : Position) : Prop :=
  if p.sideToMove = c then
    ∀ m, IsLegalMove p m → ¬ Mate c (applyMove p m) ∧
      (isCapture p m = false → CanReply c (applyMove p m))
  else CanReply c p

theorem Guarded.active (h : Guarded c p) : Active c p := by
  rw [Active, if_pos h.1]
  exact fun _ legal => ⟨h.notMate legal, h.quiet legal⟩

theorem Active.safe (h : Active c p) : ¬ Mate c p := by
  rintro ⟨mate, endSide⟩
  rw [Active] at h
  split at h
  · rename_i side
    exact Color.opponent_ne_self c (side ▸ endSide)
  · obtain ⟨a, leg, _⟩ := h
    exact mate.2 ⟨a, leg⟩

theorem Active.reply (h : Active c p) (turn : p.sideToMove = c.opponent) (hint : Hint) :
    IsLegalMove p (pick c hint p) := by
  rw [Active, if_neg (by simp [turn])] at h
  exact (h.pick_spec hint).1

theorem Active.advance (h : Active c p) (hint : Hint) (legal : IsLegalMove p m)
    (play : p.sideToMove = c.opponent → pick c hint p = m) :
    ¬ Mate c (applyMove p m) ∧ (isCapture p m = false → Active c (applyMove p m)) := by
  rw [Active] at h
  split at h <;> rename_i side
  · refine ⟨(h m legal).1, fun quiet => ?_⟩
    rw [Active, if_neg (by simp [applyMove, side])]
    exact (h m legal).2 quiet
  · constructor
    · rintro ⟨_, wins⟩
      simp [applyMove, side] at wins
    · intro quiet
      have ok := (h.pick_spec hint).2
      rw [play (opponent side), good_iff, quiet] at ok
      exact (ok.resolve_left (by decide)).active

private theorem start (ok : (okMove p (flank c) && guarded c (applyMove p (flank c))) = true) :
    CanReply c p := by
  obtain ⟨legal, safe⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨_, legal_ok legal, .inr (guarded_iff.mp safe)⟩

theorem initial (c : Color) : Active c initialPosition := by
  cases c with
  | black =>
    rw [Active, if_neg (by decide)]
    exact start (by decide +kernel)
  | white =>
    rw [Active, if_pos (by rfl)]
    intro a legal
    have all : ∀ m ∈ attacks initialPosition,
        let p := applyMove initialPosition m
        (okMove p (flank .white) && guarded .white (applyMove p (flank .white))) = true := by
      decide +kernel
    have reply := start (all a (attacks_complete legal))
    refine ⟨?_, fun _ => reply⟩
    obtain ⟨_, leg, _⟩ := reply
    exact fun mate => mate.1.2 ⟨_, leg⟩

end SolveChess.Contact
