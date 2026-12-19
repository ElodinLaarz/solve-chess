import SolveChess.Reflect.Finish

/-! # What a checked counterattack proves

Each tree yields a bounded mate from a fresh start. The same tree
also supplies a defense at any clock or previous repetition count.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon Bounds OpeningCertificate Frozen

variable {p q : Position} {hints : List Move} {n : Nat} {t : Tree} {x : Case}

/-- Keep the positions after each answer, including the finished boards. -/
def nodes : Nat → Position → Tree → List Position
  | 0, p, _ => [p]
  | _+1, p, .mate => [p]
  | n+1, p, .fork edges =>
    p :: edges.flatMap fun (a,d,child) => nodes n (applyMove (applyMove p a) d) child

theorem root (n : Nat) (p : Position) (t : Tree) : p ∈ nodes n p t := by
  cases n <;> cases t <;> simp [nodes]

/-- At each position in the list, including positions from different
    branches, every attack admits a reply back into the list. -/
def Closed (ps : List Position) : Prop :=
  ∀ p ∈ ps, ∀ a, IsLegalMove p a → ∃ d, IsLegalMove (applyMove p a) d ∧
    applyMove (applyMove p a) d ∈ ps

private theorem leaf (ok : (!noMate .black p) = true) (n : Nat) :
    Counter.test .black hints (2*n) p = true ∧ Closed [p] := by
  have mat : Mate .black p := (Counter.zero (moves := hints)).mp ok
  constructor
  · cases n with
    | zero => exact ok
    | succ n => rw [Nat.mul_succ]; exact Counter.next.mpr (.inl mat)
  intro q mem a leg
  have eq : q = p := List.mem_singleton.mp mem
  exact (mat.1.2 ⟨a, eq ▸ leg⟩).elim

theorem sound (side : p.sideToMove = .white) (ok : accepts hints n p t = true) :
    Counter.test .black hints (2*n) p = true ∧ Closed (nodes n p t) := by
  induction n generalizing p t with
  | zero => exact leaf ok 0
  | succ n ih =>
    cases t with
    | mate => exact leaf ok (n+1)
    | fork edges =>
      simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
      obtain ⟨⟨nonempty, covered⟩, choices⟩ := ok
      have play (a : Move) (leg : IsLegalMove p a) :
          ∃ d child, (a,d,child) ∈ edges ∧ d ∈ hints ∧ IsLegalMove (applyMove p a) d ∧
            Counter.test .black hints (2*n) (applyMove (applyMove p a) d) = true := by
        obtain ⟨⟨m,d,child⟩, mem, eq⟩ := covered a ((mem_fastLegalMoves_iff _ _).mpr leg)
        change m = a at eq
        subst m
        obtain ⟨⟨hint, legal⟩, pass⟩ := choices _ mem
        exact ⟨d, child, mem, hint, Contact.legal_ok legal,
          (ih (by simp [applyMove, side]) pass).1⟩
      constructor
      · have has : HasLegalMove p := by
          cases h : fastLegalMoves p with
          | nil => simp [h] at nonempty
          | cons a as => exact ⟨a, (mem_fastLegalMoves_iff _ _).mp (by simp [h])⟩
        rw [Nat.mul_succ]
        apply Counter.next.mpr
        refine .inr ⟨has, ?_⟩
        rw [if_neg (by simp [side])]
        intro a leg
        obtain ⟨d, _, _, hint, legal, won⟩ := play a leg
        apply Counter.next.mpr
        refine .inr ⟨⟨_, legal⟩, ?_⟩
        rw [if_pos (by simp [applyMove, side, Color.opponent])]
        exact ⟨d, hint, legal, won⟩
      rw [nodes]
      intro q mem a leg
      rcases List.mem_cons.mp mem with eq | later
      · subst q
        obtain ⟨d, child, edge, _, legal, _⟩ := play a leg
        exact ⟨d, legal, List.mem_cons.mpr (.inr
          (List.mem_flatMap.mpr ⟨(a,d,child), edge, root _ _ _⟩))⟩
      obtain ⟨⟨m,d,child⟩, edge, sub⟩ := List.mem_flatMap.mp later
      have rest := (ih (by simp [applyMove, side]) (choices _ edge).2).2
      obtain ⟨reply, legal, hit⟩ := rest _ sub a leg
      exact ⟨reply, legal, List.mem_cons.mpr (.inr
        (List.mem_flatMap.mpr ⟨(m,d,child), edge, hit⟩))⟩

end SolveChess.Reflect.Split.Develop.Finish
