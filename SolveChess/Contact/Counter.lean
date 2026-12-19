import SolveChess.Contact.Necessary

/-! # Counterchecks against the two attacks on the guard

Taking the exposed c-pawn with check interrupts the attack. These
prefixes exercise the extra choices and prove no result after the
countercheck. The cooperative mate paths only rule out an earlier
automatic draw by dead position.
-/

namespace SolveChess.Contact

open Square OpeningCertificate

/-- A knight develops toward the center and then attacks two pawns
    when the jumping square is clear. Every
    proposal is subject to the same legality and safety checks. -/
def counter (c : Color) : Hint := fun p =>
  let (center, jump, target) := if c = .white then (c6, b4, c2) else (c3, b5, c7)
  let own := some (⟨c.opponent, .knight⟩ : Piece)
  if p.board (Shelter.flank c).fromSq == own then Shelter.flank c
  else if p.board jump == own then ⟨jump, target, none⟩
  else if p.board center == own then ⟨center, jump, none⟩
  else ⟨wing c false, center, none⟩

namespace Counter

def black : List Move :=
  [⟨b2, b4, none⟩, ⟨g8, h6, none⟩, ⟨b4, b5, none⟩, ⟨b8, c6, none⟩,
   ⟨e2, e4, none⟩, ⟨c6, b4, none⟩, ⟨f1, c4, none⟩, ⟨b4, c2, none⟩]

def white : List Move :=
  [⟨g1, h3, none⟩, ⟨b7, b5, none⟩, ⟨b1, c3, none⟩, ⟨b5, b4, none⟩,
   ⟨c3, b5, none⟩, ⟨e7, e5, none⟩, ⟨b5, c7, none⟩]

private def follows (c : Color) : GameState → List Move → Bool
  | _, [] => true
  | s, d :: ms =>
    (s.position.sideToMove != c.opponent || act c (counter c) s == .move d) &&
      (ms.isEmpty || !isCapture s.position d) && follows c (stepState s d) ms

private theorem followOne {c : Color} {s : GameState} {m : Move} {ms : List Move}
    (head : ((s.position.sideToMove != c.opponent || act c (counter c) s == .move m) &&
      (ms.isEmpty || !isCapture s.position m)) = true)
    (rest : follows c (stepState s m) ms = true) :
    follows c s (m :: ms) = true :=
  (Bool.and_eq_true _ _).mpr ⟨head, rest⟩

private theorem trace {c : Color} {s : GameState} {ms : List Move}
    (tail : Strategy c.opponent) (inside : Inside c (counter c) s)
    (line : LegalLine s ms) (ok : follows c s ms = true) :
    Permits c.opponent (play c (counter c) tail) s ms ∧
    (Active c (ms.foldl stepState s).position →
      Inside c (counter c) (ms.foldl stepState s)) := by
  induction ms generalizing s with
  | nil => exact ⟨trivial, fun _ => inside⟩
  | cons d ms ih =>
    simp only [follows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      List.isEmpty_iff, Bool.not_eq_true'] at ok
    have step : Follows c (counter c) s d :=
      ⟨line.1.1, line.1.2, fun side => ok.1.1.resolve_left (fun ne => ne side)⟩
    have played : s.position.sideToMove = c.opponent →
        play c (counter c) tail s = .move d := fun side => by
      simp [play, inside.history, step.choice side]
    rcases ok.1.2 with rfl | quiet
    · exact ⟨⟨played, trivial⟩, fun on => .next inside step on⟩
    · obtain ⟨rest, final⟩ := ih (.next inside step ((inside.advance step).2 quiet)) line.2 ok.2
      exact ⟨⟨played, rest⟩, final⟩

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem black_line : LegalLine initialState black :=
  legal_to_live (by decide +kernel) (by decide +kernel)
    (live_of_path (ms :=
      [⟨d1, c2, none⟩, ⟨h6, g8, none⟩, ⟨c2, d1, none⟩, ⟨g8, h6, none⟩,
       ⟨d1, h5, none⟩, ⟨h6, g8, none⟩, ⟨h5, f7, none⟩]) (by decide +kernel))

private theorem black_ok : follows .white initialState black = true := by
  unfold black
  iterate 7
    apply followOne
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem black_plays (tail : Strategy .black) :
    Permits .black (play .white (counter .white) tail) initialState black :=
  (trace (c := .white) tail .start black_line black_ok).1

theorem black_inside : Inside .white (counter .white) (black.foldl stepState initialState) :=
  (trace (c := .white) (fun _ => .claimDrawNow) .start black_line black_ok).2
    (active_iff.mp (by decide +kernel))

def blackExit := stepState (black.foldl stepState initialState) ⟨d1, c2, none⟩

theorem black_exit : Exit .white (counter .white) blackExit := by
  have after : Ongoing blackExit :=
    .of_legalMove (m := ⟨h6, g8, none⟩) (by decide +kernel)
      (live_of_path (ms :=
        [⟨c2, d1, none⟩, ⟨g8, h6, none⟩, ⟨d1, h5, none⟩, ⟨h6, g8, none⟩,
         ⟨h5, f7, none⟩]) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  have legal : IsLegalMove (black.foldl stepState initialState).position ⟨d1, c2, none⟩ :=
    by decide +kernel
  refine .leave black_inside ⟨.of_legalMove legal after.not_deadPosition
    (by decide +kernel) (by decide +kernel), legal, ?_⟩ ?_ after
  · exact fun bad => absurd bad (by decide +kernel)
  · rw [← active_iff]
    decide +kernel

theorem black_interrupts :
    InCheck (black.foldl stepState initialState).position.board .white ∧
    ¬ IsLegalMove (black.foldl stepState initialState).position ⟨g1, h3, none⟩ := by
  decide +kernel

theorem white_line : LegalLine initialState white :=
  legal_to_live (by decide +kernel) (by decide +kernel)
    (live_of_path (ms :=
      [⟨d8, c7, none⟩, ⟨h3, g1, none⟩, ⟨c7, d8, none⟩, ⟨a2, a3, none⟩,
       ⟨f8, c5, none⟩, ⟨a3, a4, none⟩, ⟨d8, h4, none⟩, ⟨h2, h3, none⟩,
       ⟨h4, f2, none⟩]) (by decide +kernel))

private theorem white_ok : follows .black initialState white = true := by
  unfold white
  iterate 6
    apply followOne
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem white_plays (tail : Strategy .white) :
    Permits .white (play .black (counter .black) tail) initialState white :=
  (trace (c := .black) tail .start white_line white_ok).1

theorem white_inside : Inside .black (counter .black) (white.foldl stepState initialState) :=
  (trace (c := .black) (fun _ => .claimDrawNow) .start white_line white_ok).2
    (active_iff.mp (by decide +kernel))

def whiteExit := stepState (white.foldl stepState initialState) ⟨d8, c7, none⟩

theorem white_exit : Exit .black (counter .black) whiteExit := by
  have after : Ongoing whiteExit :=
    .of_legalMove (m := ⟨h3, g1, none⟩) (by decide +kernel)
      (live_of_path (ms :=
        [⟨c7, d8, none⟩, ⟨a2, a3, none⟩, ⟨f8, c5, none⟩, ⟨a3, a4, none⟩,
         ⟨d8, h4, none⟩, ⟨h2, h3, none⟩, ⟨h4, f2, none⟩]) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  have legal : IsLegalMove (white.foldl stepState initialState).position ⟨d8, c7, none⟩ :=
    by decide +kernel
  refine .leave white_inside ⟨.of_legalMove legal after.not_deadPosition
    (by decide +kernel) (by decide +kernel), legal, ?_⟩ ?_ after
  · exact fun bad => absurd bad (by decide +kernel)
  · rw [← active_iff]
    decide +kernel

theorem white_interrupts :
    InCheck (white.foldl stepState initialState).position.board .black ∧
    ¬ IsLegalMove (white.foldl stepState initialState).position ⟨f8, c5, none⟩ := by
  decide +kernel

end Counter
end SolveChess.Contact
