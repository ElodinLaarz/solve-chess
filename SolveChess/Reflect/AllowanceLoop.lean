import SolveChess.Reflect.Allowance

/-! # Refuting restricted wins without a deadline

At a repeated position the opponent can reuse the same replies. The
attacker's remaining allowance for moves without check can only decrease.
Induction on the number of turns to survive validates each return.
-/

namespace SolveChess.Reflect.Split.Develop.Allowance

open Horizon Bounds

inductive Loop where
  | back
  | fork (edges : List (Move × Move × Loop))

/-- Fuel bounds the size of a certificate branch. Running out is a failure,
    even if the proposed strategy would work for a finite horizon. -/
def test : Nat → List Position → Nat → Position → Loop → Bool
  | 0, _, _, _, _ => false
  | _+1, prev, _, p, .back => prev.any fun q => sameKey (positionKey p) (positionKey q)
  | fuel+1, prev, b, p, .fork es =>
    covered p b (es.map Prod.fst) && es.all fun (a,d,t) =>
      let q := applyMove p a
      okMove q d && test fuel (p :: prev) (b - cost p a) (applyMove q d) t

variable {n b fuel : Nat} {p q : Position} {prev : List Position} {t : Loop}

theorem transfer (key : positionKey p = positionKey q) (h : Survive n b q) :
    Survive n b p := by
  cases n with
  | zero => trivial
  | succ n =>
    intro a leg paid
    have eq := applyMove_eq_of_positionKey_eq key a
    unfold cost at paid ⊢
    rw [eq] at paid ⊢
    exact h a ((isLegalMove_iff_of_positionKey_eq key a).mp leg) paid

private theorem weaken {m k : Nat} (h : Survive n b p) (time : m ≤ n) (budget : k ≤ b) :
    Survive m k p := by
  induction m generalizing n k b p with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro a leg paid
      obtain ⟨d, ok, sub⟩ := h a leg (Nat.le_trans paid budget)
      exact ⟨d, ok, ih sub (Nat.le_of_succ_le_succ time) (Nat.sub_le_sub_right budget _)⟩

private theorem descend (pass : test fuel prev b p t = true)
    (earlier : ∀ q ∈ prev, Survive n b q) : Survive n b p := by
  induction n generalizing fuel prev b p t with
  | zero => trivial
  | succ n ih =>
    have here := ih pass fun q h => weaken (earlier q h) (Nat.le_succ _) (Nat.le_refl _)
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases t with
      | back =>
        obtain ⟨q,mem,key⟩ := List.any_eq_true.mp pass
        exact transfer (sameKey_iff.mp key) (earlier q mem)
      | fork es =>
        obtain ⟨cover,arms⟩ := (Bool.and_eq_true _ _).mp pass
        apply complete cover
        intro a h
        obtain ⟨⟨m,d,child⟩,mem,rfl⟩ := List.mem_map.mp h
        obtain ⟨ok,next⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp arms _ mem)
        refine ⟨d, Contact.legal_ok ok, ih next ?_⟩
        intro q was
        rcases List.mem_cons.mp was with rfl | old
        · exact weaken here (Nat.le_refl _) (Nat.sub_le _ _)
        · exact weaken (earlier q old) (Nat.le_succ _) (Nat.sub_le _ _)

theorem foreverSafe (pass : test fuel [] b p t = true) (n : Nat) : Survive n b p :=
  descend pass (by simp)

theorem necessary {s : GameState} {c : Color} {g : Strategy c}
    (safe : ∀ n, Survive n b s.position) (turn : s.position.sideToMove = c)
    (win : ForcesWin c g s) : ¬ Within c g s b := by
  let n := stateMeasure s + 1
  have byTime : ForcesBy c g s n :=
    ⟨win, fun _ line _ _ => Nat.lt_succ_of_le (line_length line)⟩
  exact excludes (safe n) turn byTime (by omega)

/-- A checked obstruction applies to both orders at any clock and history.
    The equality refers to repetition keys, including legal en passant. -/
theorem bothNecessary {s t : GameState} {plan : Loop} {c : Color}
    (pass : test fuel [] b p plan = true)
    (left : positionKey s.position = positionKey p)
    (right : positionKey (pos t.position) = positionKey p)
    (first : s.position.sideToMove = c) (other : t.position.sideToMove = c.opponent) :
    (∀ g, ForcesWin c g s → ¬ Within c g s b) ∧
    (∀ g, ForcesWin c.opponent g t → ¬ Within c.opponent g t b) := by
  constructor
  · exact fun _ => necessary (fun n => transfer left (foreverSafe pass n)) first
  · refine fun _ => necessary (fun n => ?_) other
    simpa only [pos_pos] using mirror (transfer right (foreverSafe pass n))

/- Split a wide check into independent kernel reductions. -/
namespace Parts

variable {fuel budget : Nat} {prev : List Position} {p : Position}
  {es : List (Move × Move × Loop)}

def arm (n : Nat) (xs : List Position) (b : Nat) (q : Position)
    (edge : Move × Move × Loop) : Bool :=
  let (a,d,t) := edge
  let r := applyMove q a
  okMove r d && test n (q :: xs) (b - cost q a) (applyMove r d) t

theorem fork (cover : covered p budget (es.map Prod.fst) = true)
    (children : es.all (arm fuel prev budget p) = true) :
    test (fuel+1) prev budget p (.fork es) = true :=
  (Bool.and_eq_true _ _).mpr ⟨cover,children⟩

theorem cons {a d : Move} {t : Loop}
    (ok : okMove (applyMove p a) d = true)
    (child : test fuel (p :: prev) (budget - cost p a) (applyMove (applyMove p a) d) t = true)
    (rest : es.all (arm fuel prev budget p) = true) :
    ((a,d,t) :: es).all (arm fuel prev budget p) = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨ok,child⟩,rest⟩

end Parts

end SolveChess.Reflect.Split.Develop.Allowance
