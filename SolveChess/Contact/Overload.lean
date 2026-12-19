import SolveChess.Contact.Refute

/-! # Refuting the rigid knight defense for both colors

The attacking b-pawn blocks all but one advance of its counterpart.
Split on when that advance occurs. This keeps independent kernel
reductions small and covers every legal reply allowed by the rule.
-/

namespace SolveChess.Contact

open Square

/-- The opponent gets every legal move once either side has captured.
    Until then, require a capture or restoration of the guard. -/
def rigid (c : Color) : Rule := fun p m =>
  good c p m || count p.board != 32

theorem violates {c : Color} {p : Position} {m : Move} (bad : rigid c p m = false) :
    count p.board = 32 ∧ isCapture p m = false ∧ ¬ Guarded c (applyMove p m) := by
  simp [rigid, good, ← Bool.not_eq_true, guarded_iff] at bad
  exact ⟨bad.2, Bool.eq_false_iff.mpr bad.1.1, bad.1.2⟩

set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem push {c : Color} {s : GameState} {a : Move} {tail : Script}
    (ok : (decide (s.halfMoveClock < 99) && s.position.sideToMove == c &&
      Horizon.okMove s.position a && novel s a) = true)
    (rest : test c (rigid c) tail (stepState s a) = true) :
    test c (rigid c) (some a :: tail) s = true := by
  simp only [Bool.and_eq_true] at ok
  exact (Bool.and_eq_true _ _).mpr ⟨ok.1.1.1, (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨ok.1.1.2, ok.1.2⟩, (Bool.and_eq_true _ _).mpr ⟨ok.2, rest⟩⟩⟩

private theorem reply {c : Color} {s : GameState} {tail : Script} (ds : List Move)
    (ok : (decide (s.halfMoveClock < 99) && s.position.sideToMove == c.opponent &&
      choices (rigid c) s.position == ds && !ds.isEmpty && ds.all (novel s)) = true)
    (rest : ds.all (fun d => test c (rigid c) tail (stepState s d)) = true) :
    test c (rigid c) (none :: tail) s = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  simp only [test, Bool.and_eq_true, ok.1.1.2, List.all_eq_true, beq_iff_eq]
  exact ⟨ok.1.1.1.1, ⟨ok.1.1.1.2, ok.1.2⟩, fun m mem =>
    ⟨ok.2 m mem, List.all_eq_true.mp rest m mem⟩⟩

private theorem single {p : Move → Bool} {m : Move} (h : p m = true) :
    [m].all p = true := by simp [h]

private theorem pair {p : Move → Bool} {a b : Move} (h : p a = true) (k : p b = true) :
    [a, b].all p = true := by simp [h, k]

theorem overload_white : test .white (rigid .white) (overload .white) initialState = true := by
  unfold overload
  apply push (by decide +kernel)
  apply reply [⟨g8, h6, none⟩] (by decide +kernel)
  apply single
  apply push (by decide +kernel)
  apply reply [⟨b7, b6, none⟩, ⟨b8, a6, none⟩] (by decide +kernel)
  apply pair
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨a6, b8, none⟩, ⟨b7, b6, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b7, b6, none⟩, ⟨b8, a6, none⟩] (by decide +kernel)
  apply pair
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨a6, b8, none⟩, ⟨b7, b6, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b7, b6, none⟩, ⟨b8, a6, none⟩] (by decide +kernel)
  apply pair
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨a6, b8, none⟩, ⟨b7, b6, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  decide +kernel

theorem black_must_break {f : Strategy .black} (safe : ForcesAtLeastDraw .black f initialState) :
    Breaks .white (rigid .white) f (overload .white) initialState :=
  must_break overload_white safe

theorem overload_black : test .black (rigid .black) (overload .black) initialState = true := by
  unfold overload
  apply reply [⟨g1, h3, none⟩] (by decide +kernel)
  apply single
  apply push (by decide +kernel)
  apply reply [⟨b1, a3, none⟩, ⟨b2, b3, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b2, b3, none⟩, ⟨a3, b1, none⟩] (by decide +kernel)
  apply pair
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b1, a3, none⟩, ⟨b2, b3, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b2, b3, none⟩, ⟨a3, b1, none⟩] (by decide +kernel)
  apply pair
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b1, a3, none⟩, ⟨b2, b3, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b2, b3, none⟩, ⟨a3, b1, none⟩] (by decide +kernel)
  apply pair
  · as_aux_lemma => decide +kernel
  apply push (by decide +kernel)
  apply reply [⟨b1, a3, none⟩, ⟨b2, b3, none⟩] (by decide +kernel)
  apply pair
  rotate_left
  · as_aux_lemma => decide +kernel
  decide +kernel

theorem white_must_break {f : Strategy .white} (safe : ForcesAtLeastDraw .white f initialState) :
    Breaks .black (rigid .black) f (overload .black) initialState :=
  must_break overload_black safe

end SolveChess.Contact
