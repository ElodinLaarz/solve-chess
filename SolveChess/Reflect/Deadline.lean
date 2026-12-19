import SolveChess.Reflect.Develop
import SolveChess.Reflect.Match
import SolveChess.Horizon.Extend
import SolveChess.Shelter.Filter

/-! # How far must a win continue at an opening exit?

Count attacking turns. A win by either side before the specified
deadline needs a forced mate for White on the direct side of some
pair. The test ignores draw claims, which can only help the defender.
-/

namespace SolveChess.Reflect.Split.Develop

open Bounds Frozen Horizon OpeningCertificate

variable {c : Color} {s : GameState} {p q : Position} {n k : Nat}
    {g : Strategy c} {b : Book}

/-- Used at a turn for the attacker. Stalemate fails at either ply. -/
def rush (c : Color) : Nat → Position → Bool
  | 0, _ => false
  | n+1, p =>
    (fastLegalMoves p).any fun m =>
      let r := applyMove p m
      if n = 0 then !noMate c r
      else match fastLegalMoves r with
        | [] => !noMate c r
        | d :: ds => (d :: ds).all fun a => rush c n (applyMove r a)

theorem next : rush c (n+1) p = true ↔
    ∃ m, IsLegalMove p m ∧
      let r := applyMove p m
      Mate c r ∨ HasLegalMove r ∧ ∀ d, IsLegalMove r d → rush c n (applyMove r d) = true := by
  rw [rush, List.any_eq_true]
  simp only [mem_fastLegalMoves_iff]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  generalize applyMove p m = r
  split
  · subst n
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Contact.noMate_iff, Classical.not_not]
    exact ⟨Or.inl, fun w => w.resolve_right (by
      rintro ⟨⟨d, leg⟩, every⟩
      exact Bool.false_ne_true (every d leg))⟩
  cases moves : fastLegalMoves r with
  | nil =>
    have no : ¬ HasLegalMove r := by simp [HasLegalMove, ← mem_fastLegalMoves_iff, moves]
    simp [← Bool.not_eq_true, Contact.noMate_iff, no]
  | cons d ds =>
    have has : HasLegalMove r := ⟨d, (mem_fastLegalMoves_iff _ _).mp (by simp [moves])⟩
    have no : ¬ Mate c r := fun mate => mate.1.2 has
    simp only [no, has, false_or, true_and, List.all_eq_true, ← mem_fastLegalMoves_iff, moves]

theorem key (eq : positionKey p = positionKey q) : rush c n p = rush c n q := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Bool.eq_iff_iff.mpr
    rw [next, next]
    simp only [isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]

theorem longer (win : rush c n p = true) (le : n ≤ k) : rush c k p = true := by
  induction n generalizing k p with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨m, leg, result⟩ := next.mp win
      exact next.mpr ⟨m, leg, result.imp_right fun h =>
        ⟨h.1, fun d l => ih (h.2 d l) (by omega)⟩⟩

theorem flipped (win : rush c n p = true) : rush c.opponent n (pos p) = true := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨m, leg, result⟩ := next.mp win
    refine next.mpr ⟨move m, legal.mpr leg, ?_⟩
    rw [apply_move]
    rcases result with yes | ⟨has, all⟩
    · exact .inl (mated.mpr yes)
    refine .inr ⟨movable.mpr has, fun a ok => ?_⟩
    have h := ih (all (move a) (legal.mp (by simpa)))
    rwa [← apply_move, move_move] at h

theorem needed (side : s.position.sideToMove = c) (win : ForcesBy c g s k)
    (limit : k ≤ 2*n) : rush c n s.position = true := by
  induction n generalizing k s with
  | zero =>
    have live := (Shelter.winningMove win.1 side).1
    have := win.2 [] trivial trivial live
    omega
  | succ n ih =>
    obtain ⟨live, m, pick, leg⟩ := Shelter.winningMove win.1 side
    refine next.mpr ⟨m, leg, ?_⟩
    by_cases mate : Mate c (applyMove s.position m)
    · exact .inl mate
    have tail := win.restrictTo (ms := [m]) ⟨⟨live, leg⟩, trivial⟩ ⟨fun _ => pick, trivial⟩
    have h : Holds c (fun _ => m) 0 (stepState s m).position := mate
    obtain ⟨line, len, _, _, _, ongoing, _⟩ := h.continuation tail.1
    rw [List.length_eq_zero_iff.mp len] at ongoing
    have turn : (stepState s m).position.sideToMove = c.opponent := by
      simp [stepState, applyMove, side]
    refine .inr ⟨ongoing.hasLegalMove, fun d legal => ?_⟩
    have path : LegalLine s [m,d] := ⟨⟨live, leg⟩, ⟨ongoing, legal⟩, trivial⟩
    have follows : Permits c g s [m,d] :=
      ⟨fun _ => pick, fun bad => by simp [turn] at bad, trivial⟩
    exact ih (by simp [stepState, applyMove, side]) (win.restrictTo path follows)
      (by simp; omega)

/-- Induction on time remaining also covers returns to earlier rows. -/
theorem exit {r : Nat} (ok : check b = true) (lookup : Replies.listed b.home p k = true)
    (limit : n + b.turn.lower p ≤ b.rounds + r) (win : rush .white n p = true) :
    ∃ e ∈ b.exits.entries, rush .white r e.position = true := by
  induction n generalizing p k with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨_, found, _⟩ := Replies.listed_iff.mp lookup
    obtain ⟨e, mem, eq, _⟩ := Table.find?_mem found
    rw [← b.turn.lower_respects _ _ eq] at limit
    rw [← key eq] at win
    obtain ⟨m, leg, result⟩ := next.mp win
    obtain ⟨d, legal, target⟩ := reply ((rows ok mem).2 m leg)
    obtain ⟨_, all⟩ := result.resolve_left (fun mate => mate.1.2 ⟨_, legal⟩)
    have yes := all d legal
    rcases target with mate | ⟨back, turn⟩ | ⟨done, outside⟩
    · cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨a, valid, _⟩ := next.mp yes
        exact (mate.2 ⟨_, valid⟩).elim
    · exact ih back (by omega) yes
    obtain ⟨_, out, _⟩ := Replies.listed_iff.mp outside
    obtain ⟨x, hx, same, _⟩ := Table.find?_mem out
    exact ⟨x, hx, by rw [key same]; exact longer yes (by omega)⟩

/-- White's first attack and Black's first reply have already
    happened at each root. In the split game White spent one extra
    ply first. Both sides get the same number of attacking turns. -/
theorem opening {r : Nat} (ok : check b = true) (win : ForcesBy c g initialState k)
    (limit : k ≤ 2 * (1 + b.rounds + r) + (if c = .white then 0 else 1)) :
    ∃ e ∈ b.exits.entries, rush .white r e.position = true := by
  cases c with
  | white =>
    obtain ⟨_ | ⟨m, _ | ⟨d, _ | rest⟩⟩, len, line, ours, theirs, _, _⟩ :=
      (black_holds b.file).continuation win.1 <;> try simp at len
    have pick : jump b.file = d := Action.move.inj (theirs.2.1 rfl)
    subst d
    have tail := win.restrictTo line ours
    have yes : rush .white (b.rounds + r) (direct b.file m) = true := by
      refine needed ?_ tail ?_
      · rfl
      simp at limit ⊢
      omega
    have root := starts ok line.1.2
    exact exit ok root.1 (by have := root.2; omega) yes
  | black =>
    obtain ⟨_ | ⟨u, _ | ⟨a, _ | ⟨v, _ | rest⟩⟩⟩, len, line, ours, theirs, _, _⟩ :=
      (white_holds b.file).continuation win.1 <;> try simp at len
    have firstMove : white b.file initialPosition = u := Action.move.inj (theirs.1 rfl)
    rw [(first b.file).2] at firstMove
    subst u
    have chosen := after_single (f := b.file) (a := a) line.2.1.2
    have last : white b.file (applyMove (single b.file) a) = v :=
      Action.move.inj (theirs.2.2.1 rfl)
    rw [chosen.2.1] at last
    subst v
    have tail := win.restrictTo line ours
    have yes : rush .black (b.rounds + r) (delayed b.file a) = true := by
      refine needed ?_ tail ?_
      · rfl
      simp at limit ⊢
      omega
    have reflected : rush .white (b.rounds + r) (direct b.file (move a)) = true := by
      rw [← key chosen.2.2.2]
      exact flipped yes
    have root := starts ok chosen.1
    exact exit ok root.1 (by have := root.2; omega) reflected

/-- With three rounds after the root and four more at the exits,
    White cannot force mate in 16 plies or Black in 17. -/
theorem eighth (ok : check b = true) (size : b.rounds = 3)
    (extra : ∀ e ∈ b.exits.entries, rush .white 4 e.position = false) :
    ¬ ForcesBy c g initialState (if c = .white then 16 else 17) := by
  intro win
  obtain ⟨e, mem, yes⟩ := opening (r := 4) ok win (by rw [size]; split <;> decide)
  exact Bool.false_ne_true ((extra e mem).symm.trans yes)

end SolveChess.Reflect.Split.Develop
