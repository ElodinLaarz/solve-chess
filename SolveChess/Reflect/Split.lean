import SolveChess.Reflect.Routes

/-! # A single family of opening obligations for both players -/

namespace SolveChess.Reflect.Split

open Bounds Frozen Horizon OpeningCertificate

variable {f : Fin 8} {hi : Upper}

theorem black_holds (f : Fin 8) : Holds .white (black f) 2 initialPosition := by
  rw [Holds, if_pos (by rfl)]
  intro a leg
  rw [Holds, if_neg (by simp [applyMove, initialPosition, Color.opponent])]
  refine ⟨(after_first f leg).1, ?_⟩
  rw [Holds]
  exact fun mat => by cases mat.2

theorem white_holds (f : Fin 8) : Holds .black (white f) 3 initialPosition := by
  rw [Holds, if_neg (by decide), (first f).2]
  refine ⟨(first f).1, ?_⟩
  change Holds .black (white f) 2 (single f)
  rw [Holds, if_pos (by rfl)]
  intro a leg
  rw [Holds, if_neg (by simp [single, applyMove, initialPosition, Color.opponent]),
    (after_single leg).2.1]
  refine ⟨(after_single leg).2.2.1, ?_⟩
  rw [Holds]
  exact fun mat => by cases mat.2

/-- These are the twenty positions to defend. The attacker is White. -/
def Covered (f : Fin 8) (hi : Upper) : Prop :=
  ∀ m, IsLegalMove initialPosition m → hi (direct f m) = 0

theorem black_cut (hit : Covered f hi) :
    AtCut .white (black f) 2 initialState (fun t => hi t.position ≤ t.halfMoveClock) := by
  rintro (_ | ⟨m, _ | ⟨a, _ | rest⟩⟩) len path kept _ <;> try simp at len
  have eq : jump f = a := Action.move.inj (kept.2.1 rfl)
  subst a
  exact Nat.le_trans (Nat.le_of_eq (hit _ path.1.2)) (Nat.zero_le _)

theorem white_cut (r : Respects hi) (hit : Covered f hi) :
    AtCut .black (white f) 3 initialState
      (fun t => (hi ∘ pos) t.position ≤ t.halfMoveClock) := by
  rintro (_ | ⟨m, _ | ⟨a, _ | ⟨u, _ | rest⟩⟩⟩) len path kept _ <;> try simp at len
  have start : white f initialPosition = m := Action.move.inj (kept.1 rfl)
  rw [(first f).2] at start
  subst m
  have choice := after_single (f := f) (a := a) path.2.1.2
  have eq : white f (applyMove (single f) a) = u := Action.move.inj (kept.2.2.1 rfl)
  rw [choice.2.1] at eq
  subst u
  have ok : hi (pos (delayed f a)) = 0 := (r _ _ choice.2.2.2).trans (hit _ choice.1)
  exact Nat.le_trans (Nat.le_of_eq ok) (Nat.zero_le _)

theorem defend_white (r : Respects hi) (ok : ∀ p, UpperOK noKeys .white hi p)
    (hit : Covered f hi) :
    ForcesAtLeastDraw .white
      (splice initialState 3 .black (white f) (resume .black (hi ∘ pos))) initialState :=
  (white_holds f).continueWith (upper ok) (white_cut r hit)

theorem defend_black (ok : ∀ p, UpperOK noKeys .white hi p) (hit : Covered f hi) :
    ForcesAtLeastDraw .black (splice initialState 2 .white (black f) (resume .white hi)) initialState :=
  (black_holds f).continueWith ok (black_cut hit)

/-- The executable players take only the file and a clock function.
    Proofs of coverage and soundness enter solely in the draw certificate. -/
def playWhite (f : Fin 8) (hi : Upper) : Strategy .white :=
  splice initialState 3 .black (white f) (resume .black (hi ∘ pos))

def playBlack (f : Fin 8) (hi : Upper) : Strategy .black :=
  splice initialState 2 .white (black f) (resume .white hi)

/-- A single bound against White on one file would settle both defenses. -/
def finish (r : Respects hi) (ok : ∀ p, UpperOK noKeys .white hi p) (hit : Covered f hi) :
    WeakSolution :=
  .draw (playWhite f hi) (defend_white r ok hit) (playBlack f hi) (defend_black ok hit)

end SolveChess.Reflect.Split
