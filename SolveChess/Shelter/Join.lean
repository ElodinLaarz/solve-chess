import SolveChess.Shelter.Sound

/-! # The obligation after the fourth attacking move

The early policy and its continuation are both executable. To play
for a draw from the opening using this pair, a full defense must now
cover every still-live endpoint after both phases.
-/

namespace SolveChess.Shelter

open Horizon Bounds

def Covered (c : Color) (n : Nat) (s : GameState) (hi : Upper) : Prop :=
  AtCut c start n s fun u =>
    AtCut c (reply c) 3 u fun t => hi t.position ≤ t.halfMoveClock

def play (c : Color) (n : Nat) (s : GameState) (hi : Upper) : Strategy c.opponent :=
  splice s n c start (splice s (n + 3) c (reply c) (resume c hi))

private theorem history (s : GameState) (ms : List Move) :
    (ms.foldl stepState s).history.length = s.history.length + ms.length := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [stepState, List.length_cons]
    omega

theorem join {c : Color} {n : Nat} {s : GameState} {hi : Upper}
    (ok : route c n s.position = true) (valid : ∀ p, UpperOK noKeys c hi p)
    (bounds : Covered c n s hi) : ForcesAtLeastDraw c.opponent (play c n s hi) s := by
  apply (earlier ok).join
  intro ms len legal keeps going
  have h := (later ok ms len legal keeps going).2
  have eq : splice s (n + 3) c (reply c) (resume c hi) =
      splice (ms.foldl stepState s) 3 c (reply c) (resume c hi) := by
    funext t
    simp only [splice, history, len, Nat.add_assoc]
  rw [eq]
  exact h.continueWith valid (bounds ms len legal keeps going)

end SolveChess.Shelter
