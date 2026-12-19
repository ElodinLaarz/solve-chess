import SolveChess.Horizon.Close
import SolveChess.Reflect.Table

/-! # Cover an opening with a rule and a table

A reply may finish by force without storing a row for the final
board. Otherwise the clock and the earliest possible turn both
matter. The clock supports a full-game continuation. The turn
prevents a shortcut from invalidating a finite deadline.
-/

namespace SolveChess.Reflect.Split.Develop

open Bounds Horizon Frozen Square

structure Book where
  file : Fin 8
  home : Table
  exits : Table
  turn : Table
  rounds : Nat
  hints : List (Move × Square)

def strike (p : Position) (hint : Move × Square) : Bool :=
  okMove p hint.1 && Close.test (applyMove p hint.1) hint.2 hint.1.toSq

def inside (b : Book) (p : Position) (t k : Nat) : Bool :=
  Replies.listed b.home p k && decide (b.turn.lower p ≤ t)

def edge (b : Book) (p : Position) (t k : Nat) : Bool :=
  (b.hints.any (strike p)) ||
  (fastLegalMoves p).any fun m =>
    let r := applyMove p m
    let j := tick p k m
    inside b r t j || (decide (b.rounds ≤ t) && Replies.listed b.exits r j)

/-- Turn zero is just after the opening push. A row with turn t
    must cover every attack with a reply usable at turn t + 1. -/
def check (b : Book) : Bool :=
  (fastLegalMoves initialPosition).all (fun m => inside b (direct b.file m) 0 0) &&
  b.home.entries.toList.all fun e =>
    b.home.shows e && e.position.sideToMove == .white &&
    (fastLegalMoves e.position).all fun m =>
      edge b (applyMove e.position m) (b.turn.lower e.position + 1) (tick e.position e.bound m)

variable {b : Book} {p : Position} {t k : Nat} {hi : Upper}

/-- A reply can mate, return to the table or leave. An exit must
    have consumed at least the promised number of rounds. -/
theorem reply (pass : edge b p t k = true) :
    ∃ m, IsLegalMove p m ∧
      let r := applyMove p m
      let j := tick p k m
      IsCheckmate r ∨ (Replies.listed b.home r j = true ∧ b.turn.lower r ≤ t) ∨
        (b.rounds ≤ t ∧ Replies.listed b.exits r j = true) := by
  simp only [edge, inside, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, mem_fastLegalMoves_iff, strike] at pass
  rcases pass with ⟨h, _, legal, ok⟩ | ⟨m, legal, tail⟩
  · exact ⟨_, Contact.legal_ok legal, .inl (Close.mate ok)⟩
  exact ⟨m, legal, .inr tail⟩

theorem rows (ok : check b = true) {e : Entry} (mem : e ∈ b.home.entries) :
    e.position.sideToMove = .white ∧ ∀ m, IsLegalMove e.position m →
      edge b (applyMove e.position m) (b.turn.lower e.position + 1)
        (tick e.position e.bound m) = true := by
  have row := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 e (Array.mem_toList_iff.mpr mem)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, mem_fastLegalMoves_iff] at row
  exact ⟨row.1.2, row.2⟩

theorem starts (ok : check b = true) {m : Move} (legal : IsLegalMove initialPosition m) :
    Replies.listed b.home (direct b.file m) 0 = true ∧ b.turn.lower (direct b.file m) ≤ 0 := by
  have root := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 m
    ((mem_fastLegalMoves_iff _ _).mpr legal)
  simpa only [inside, Bool.and_eq_true, decide_eq_true_eq] using root

def base (hi : Upper) : Upper := fun p => min (Counter.bound .black [] 0 p) (hi p)

theorem base_key (r : Respects hi) : Respects (base hi) := by
  intro p q eq
  simp only [base, Counter.respects .black [] 0 p q eq, r p q eq]

theorem valid (ok : check b = true) (r : Respects hi)
    (safe : ∀ p, UpperOK noKeys .white hi p) (done : answers hi b.exits = true) :
    ∀ p, UpperOK noKeys .white (Replies.extend .white b.home (base hi)) p := by
  have combined : ∀ p, UpperOK noKeys .white (base hi) p :=
    upperOK_min (Counter.valid .black [] 0) safe
  refine Replies.valid_of_replies (base_key r) combined ?_
  intro e mem side m leg
  obtain ⟨d, legal, next⟩ := reply ((rows ok mem).2 m leg)
  refine ⟨⟨d, legal⟩, Replies.needed_le.mpr (.inr ⟨d, legal, Replies.cost_le ?_⟩)⟩
  rcases next with mate | ⟨back, _⟩ | ⟨_, leave⟩
  · have win : Mate .black (applyMove (applyMove e.position m) d) :=
      ⟨mate, by simp [applyMove, side, Color.opponent]⟩
    have test : Counter.test .black [] 0 (applyMove (applyMove e.position m) d) = true :=
      Counter.zero.mpr win
    simp [Table.upperWith, base, Counter.bound, test]
  · obtain ⟨_, found, le⟩ := Replies.listed_iff.mp back
    apply Nat.le_trans (Nat.min_le_left _ _)
    simpa only [Table.upper, found, Option.getD_some] using le
  obtain ⟨_, found, le⟩ := Replies.listed_iff.mp leave
  obtain ⟨x, hx, eq, same⟩ := Table.find?_mem found
  have bound := of_decide_eq_true (List.all_eq_true.mp done x (Array.mem_toList_iff.mpr hx))
  rw [r _ _ eq, same] at bound
  exact Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans bound le))

/-- Both defenses play from the table and one continuation bound.
    The supplied rule for the exits still has to be proved. -/
def finish (ok : check b = true) (r : Respects hi) (safe : ∀ p, UpperOK noKeys .white hi p)
    (done : answers hi b.exits = true) : WeakSolution :=
  let root : roots b.file b.home = true := List.all_eq_true.mpr fun _ h =>
    (starts ok ((mem_fastLegalMoves_iff _ _).mp h)).1
  Split.finish (Replies.respects _ _ (base_key r)) (valid ok r safe done)
    (roots_covered _ root)

end SolveChess.Reflect.Split.Develop
