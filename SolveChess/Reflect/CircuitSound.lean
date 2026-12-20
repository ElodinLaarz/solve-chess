import SolveChess.Reflect.Circuit

/-! # Closing branches by repetition key

At a fork we first prove that every escape has an answer in the
collected list. We can then use that fact deeper on the same path.
This order avoids assuming that any unverified cycle is safe.
-/

namespace SolveChess.Reflect.Split.Develop.Circuit

open Bounds Frozen Horizon OpeningCertificate

def Supported (ps : List Position) (p : Position) : Prop :=
  ∀ a, IsLegalMove p a → ∃ d, IsLegalMove (applyMove p a) d ∧
    let r := applyMove (applyMove p a) d
    Fast.fastInCheck r.board r.sideToMove = true ∧ r ∈ ps

theorem root (n : Nat) (p : Position) (t : Tree) : p ∈ nodes n p t := by
  cases n <;> cases t <;> simp [nodes]

private theorem sound {n : Nat} {past ps : List Position} {p : Position} {t : Tree}
    (ok : test n past p t = true)
    (prior : ∀ q ∈ past, Supported ps q)
    (sub : ∀ q ∈ nodes n p t, q ∈ ps) :
    ∀ q ∈ nodes n p t, Supported ps q := by
  cases t with
  | mate =>
    rw [test] at ok
    have mat : Mate .black p := (Counter.zero (moves := [])).mp ok
    intro q mem a leg
    replace mem : q = p := by cases n <;> simpa [nodes] using mem
    exact (mat.1.2 ⟨a, mem ▸ leg⟩).elim
  | back =>
    rw [test] at ok
    obtain ⟨v, found, eq⟩ := Finish.known_iff.mp ok
    intro q mem a leg
    replace mem : q = p := by cases n <;> simpa [nodes] using mem
    subst q
    rw [← applyMove_eq_of_positionKey_eq eq]
    exact prior v found a ((isLegalMove_iff_of_positionKey_eq eq _).mpr leg)
  | fork edges =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [test, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
        beq_iff_eq, List.contains_iff_mem] at ok
      obtain ⟨⟨_, covered⟩, choices⟩ := ok
      rw [nodes] at sub ⊢
      have child {a d t} (edge : (a,d,t) ∈ edges) :
          ∀ q ∈ nodes n (applyMove (applyMove p a) d) t, q ∈ ps := by
        intro q mem
        exact sub _ (List.mem_cons.mpr (.inr
          (List.mem_flatMap.mpr ⟨(a,d,t), edge, mem⟩)))
      have here : Supported ps p := by
        intro a leg
        obtain ⟨⟨m,d,t⟩, edge, eq⟩ := covered a ((mem_fastLegalMoves_iff _ _).mpr leg)
        change m = a at eq
        subst m
        exact ⟨d, Contact.legal_ok (choices _ edge).1.1.2, (choices _ edge).1.2,
          child edge _ (root _ _ _)⟩
      intro q mem
      rcases List.mem_cons.mp mem with eq | later
      · exact eq ▸ here
      obtain ⟨⟨a,d,t⟩, edge, hit⟩ := List.mem_flatMap.mp later
      refine sound (n := n) (choices _ edge).2 ?_ (child edge) _ hit
      intro r earlier
      rcases List.mem_cons.mp earlier with first | old
      · exact first ▸ here
      exact prior _ old
termination_by n

theorem supports {xs : List Plan} (ok : xs.all Plan.check = true) :
    ∀ p ∈ collect xs, Supported (collect xs) p := by
  intro p mem
  obtain ⟨x, h, hit⟩ := List.mem_flatMap.mp mem
  have pass := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok x h)
  exact sound pass.2 (by simp) (fun q m => List.mem_flatMap.mpr ⟨x, h, m⟩) p hit

theorem closed {xs : List Plan} (ok : xs.all Plan.check = true) :
    Finish.Closed (collect xs) := by
  intro p mem a leg
  obtain ⟨d, can, _, next⟩ := supports ok p mem a leg
  exact ⟨d, can, next⟩

end SolveChess.Reflect.Split.Develop.Circuit
