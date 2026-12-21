import SolveChess.Fifth.Play
import SolveChess.Horizon.Continuation

/-! # The policy after the fifth attack

Use the length of the actual history to change stages. Each switch
keeps all draw claims available. After the fifth attack, a table
with a sound upper bound can take over at the current clock.
-/

namespace SolveChess.Fifth

open Shelter Horizon OpeningCertificate Bounds

variable {s : GameState} {n : Nat} {c : Color} {g : Strategy c.opponent} {hi : Upper}

def play (c : Color) (n : Nat) (s : GameState) (tail : Strategy c.opponent) :
    Strategy c.opponent :=
  splice s (n+1) c start
    (splice s (n+2) c (chooseThird c)
      (splice s (n+5) c (chooseFourth c) tail))

theorem guards (early : route c n s.position = true)
    (side : turnAfter (n+1) s.position.sideToMove = c.opponent)
    (ok : check c n s.position = true) : Guards c (play c n s g) (n+5) s := by
  apply (through_third early).guard (k := 4)
  · intro t _ lt
    simp [play, splice, lt]
  intro ms len line follows _
  obtain ⟨d, good⟩ := listed ok len line follows
  let u := ms.foldl stepState s
  have turn : u.position.sideToMove = c.opponent := by
    unfold u
    rw [turn_fold, len, side]
  have clock : u.history.length = s.history.length + (n+1) := (history_length s ms).trans (by rw [len])
  have picked := selected good
  have leg := Contact.legal_ok ((Bool.and_eq_true _ _).mp picked).1
  have safe : ¬ Frozen.Mate c u.position := fun mate => mate.1.2 ⟨_, leg⟩
  change Guards c (play c n s g) 4 u
  refine ⟨safe, fun _ => ?_⟩
  rw [if_neg (by simp [turn])]
  refine ⟨chooseThird c u.position, ?_, leg, ?_⟩
  · change play c n s g u = _
    simp only [play, splice]
    rw [if_neg (by omega), if_pos (by omega)]
    rfl
  let v := stepState u (chooseThird c u.position)
  have late : Holds c (chooseFourth c) 3 v.position := finish_three turn picked
  apply late.guard (k := 0)
  · intro t lo lt
    have size : v.history.length = u.history.length + 1 := rfl
    simp only [play, splice]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  intro tail eq path kept _
  exact (late.after (Nat.le_of_eq eq) path kept).notMate

/-- Only the live endpoints of this specific player need bounds. -/
def Covered (c : Color) (n : Nat) (s : GameState) (hi : Upper) : Prop :=
  ∀ ms : List Move, ms.length = n+5 → LegalLine s ms →
    Permits c.opponent (play c n s (resume c hi)) s ms → Ongoing (ms.foldl stepState s) →
    hi (ms.foldl stepState s).position ≤ (ms.foldl stepState s).halfMoveClock

theorem continueWith (h : Guards c (play c n s (resume c hi)) (n+5) s)
    (ok : ∀ p, UpperOK noKeys c hi p) (cover : Covered c n s hi) :
    ForcesAtLeastDraw c.opponent (play c n s (resume c hi)) s := by
  apply h.finish
  intro ms len line kept live
  have safe := (h.after (Nat.le_of_eq len) line kept).safe
  have tail := Bounds.defend_safe ok (fun _ bad => (Bool.false_ne_true bad).elim)
    (cover ms len line kept live) safe
  have eq : resume c hi = Bounds.defend noKeys c hi (Frozen.claimLimit (ms.foldl stepState s)) := by
    funext t
    simp [resume, Bounds.defend, Frozen.Request, noKeys]
  rw [← eq] at tail
  apply keepLaterActions tail
  intro t late
  rw [history_length, len] at late
  simp only [play, splice]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Only the prefix matters when deciding whether there is any
    successful continuation. -/
theorem replace_tail (tail : Strategy c.opponent) :
    switchAt s (n+5) (play c n s g) tail = play c n s tail := by
  funext t
  unfold switchAt
  by_cases short : t.history.length < s.history.length + (n+5)
  · simp [play, splice, short]
  simp only [play, splice]
  rw [if_neg short, if_neg (by omega), if_neg (by omega), if_neg short]

theorem can_extend (h : Guards c (play c n s g) (n+5) s) :
    (∃ tail, ForcesAtLeastDraw c.opponent (play c n s tail) s) ↔
      Defensible c (play c n s g) (n+5) s := by
  simpa only [replace_tail] using extend_iff h

theorem restart_from (h : Guards c (play c n s g) (n+5) s)
    (ok : Defensible c (play c n s g) (n+5) s) :
    ForcesAtLeastDraw c.opponent (play c n s (restart c)) s := by
  simpa only [replace_tail] using ok.safe h

end SolveChess.Fifth
