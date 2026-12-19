import SolveChess.Reflect.FinishResult

/-! # Start a forced win anywhere inside a checked tree

The original player may have used up part of its budget already.
The same list of moves and the original deadline still suffice.
The repetition and clock checks concern the new start.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon OpeningCertificate Bounds

variable {p q : Position} {n : Nat} {hints : List Move} {t : Tree} {x : Case}
  {xs : List Case} {s : GameState}

theorem inside (side : p.sideToMove = .white) (pass : accepts hints n p t = true)
    (mem : q ∈ nodes n p t) :
    Counter.test .black hints (2*n) q = true := by
  induction n generalizing p t with
  | zero =>
    have eq : q = p := List.mem_singleton.mp mem
    exact eq.symm ▸ (sound side pass).1
  | succ n ih =>
    cases t with
    | mate =>
      have eq : q = p := List.mem_singleton.mp mem
      subst q
      exact (sound side pass).1
    | fork edges =>
      rw [nodes] at mem
      rcases List.mem_cons.mp mem with eq | later
      · subst q
        exact (sound side pass).1
      obtain ⟨⟨a,d,child⟩, edge, hit⟩ := List.mem_flatMap.mp later
      have branch := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp pass).2 _ edge
      have tail := (Bool.and_eq_true _ _).mp branch |>.2
      rw [Nat.mul_succ]
      exact Counter.more (Counter.more (ih (by simp [applyMove, side]) tail hit))

def choose (xs : List Case) (p : Position) : Option Case :=
  xs.find? fun x => known (nodes x.depth x.position x.tree) p

theorem finds (hit : known (collect xs) p = true) : ∃ x, choose xs p = some x := by
  obtain ⟨q, mem, eq⟩ := known_iff.mp hit
  obtain ⟨x, yes, member⟩ := List.mem_flatMap.mp mem
  cases h : choose xs p with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have no := List.find?_eq_none.mp h x yes
    exact (no (known_iff.mpr ⟨q, member, eq⟩)).elim

theorem chosen (ok : xs.all Case.check = true) (hit : choose xs p = some x) :
    Counter.test .black x.hints (2*x.depth) p = true := by
  have checked := List.all_eq_true.mp ok x (List.mem_of_find?_eq_some hit)
  obtain ⟨paths, pass⟩ := (Bool.and_eq_true _ _).mp checked
  have side : x.position.sideToMove = .white := eq_of_beq ((Bool.and_eq_true _ _).mp paths).2
  unfold choose at hit
  have used := List.find?_some hit
  obtain ⟨q, mem, eq⟩ := known_iff.mp used
  rw [← Counter.key eq]
  exact inside side pass mem

theorem direct (ok : xs.all Case.check = true) (hit : choose xs s.position = some x)
    (fresh : once s = true) (early : s.halfMoveClock + 2*x.depth < 100) :
    ForcesBy .black x.black s (2*x.depth) :=
  Counter.forces (chosen ok hit) early (count_lt fresh)

theorem split (ok : xs.all Case.check = true) (hit : choose xs (pos s.position) = some x)
    (fresh : once s = true) (early : s.halfMoveClock + 2*x.depth < 100) :
    ForcesBy .white x.white s (2*x.depth) := by
  have flipped := Queen.reflected (chosen ok hit)
  rw [pos_pos] at flipped
  exact Counter.forces flipped early (count_lt fresh)

end SolveChess.Reflect.Split.Develop.Finish
