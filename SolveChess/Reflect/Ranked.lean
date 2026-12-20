import SolveChess.Reflect.FinishResult
import SolveChess.Replay

/-! # Playing a checked counterattack without searching again

Label every ply of a checked tree with 100 minus its remaining budget.
For a position reached in several ways, use the largest label. Every
move chosen by the player and every legal escape must increase it.
-/

namespace SolveChess.Reflect.Split.Develop.Finish.Ranked

open Horizon Bounds Frozen OpeningCertificate

variable {p q : Position} {c : Color} {r : Lower} {n v : Nat} {xs : List (Position × Nat)}
  {hints : List Move} {t : Tree} {x : Case}

def rows : Nat → Position → Tree → List (Position × Nat)
  | 0, p, _ => [(p, 100)]
  | _+1, p, .mate => [(p, 100)]
  | n+1, p, .fork edges =>
    (p, 100 - 2*(n+1)) :: edges.flatMap fun (a,d,child) =>
      let q := applyMove p a
      (q, 100 - (2*n+1)) :: rows n (applyMove q d) child

private theorem rootRow (n : Nat) (p : Position) (t : Tree) :
    ∃ v, (p, v) ∈ rows n p t ∧ 100 - 2*n ≤ v := by
  cases n <;> cases t <;> simp [rows]
  left
  omega

def lookup (k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i,v) :: rest => max (if i = k then v else 0) (lookup k rest)

def score (xs : List (Position × Nat)) : Lower :=
  let table := xs.map fun (p,v) => (Replay.code p, v)
  fun p => lookup (Replay.code p) table

theorem same (xs : List (Position × Nat)) : Respects (score xs) := by
  intro p q eq
  simp only [score, Replay.code, eq]

theorem stored (mem : (p, v) ∈ xs) : v ≤ score xs p := by
  induction xs with
  | nil => contradiction
  | cons head rest ih =>
    rcases List.mem_cons.mp mem with eq | hit
    · subst head
      simp [score, lookup, Nat.le_max_left]
    exact Nat.le_trans (ih hit) (Nat.le_max_right _ _)

private theorem found (yes : 0 < score xs p) :
    ∃ q, (q, score xs p) ∈ xs ∧ positionKey q = positionKey p := by
  induction xs with
  | nil => exact (Nat.lt_irrefl 0 yes).elim
  | cons head rest ih =>
    rcases head with ⟨q, v⟩
    have eq : score ((q,v) :: rest) p =
        max (if Replay.code q = Replay.code p then v else 0) (score rest p) := rfl
    rw [eq] at yes ⊢
    by_cases h : Replay.code q = Replay.code p <;> simp only [h, ↓reduceIte] at yes ⊢
    · by_cases le : score rest p ≤ v
      · rw [Nat.max_eq_left le]
        exact ⟨q, .head _, Replay.keyCode_inj h⟩
      rw [Nat.max_eq_right (by omega : v ≤ score rest p)]
      obtain ⟨u, hit, key⟩ := ih (by omega)
      exact ⟨u, .tail _ hit, key⟩
    rw [Nat.zero_max]
    obtain ⟨u, hit, key⟩ := ih (by omega)
    exact ⟨u, .tail _ hit, key⟩

def Progress (c : Color) (r : Lower) (p : Position) (v : Nat) : Prop :=
  Mate c p ∨ v < 100 ∧ HasLegalMove p ∧
    (if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ v < r (applyMove p m)
     else ∀ m, IsLegalMove p m → v < r (applyMove p m))

def Valid (c : Color) (r : Lower) : Prop := ∀ p, 0 < r p → Progress c r p (r p)

private theorem tree (side : p.sideToMove = .white) (ok : accepts hints n p t = true)
    (fits : 2*n < 100) (le : ∀ q v, (q,v) ∈ rows n p t → v ≤ r q) :
    ∀ q v, (q,v) ∈ rows n p t → Progress .black r q v := by
  induction n generalizing p t with
  | zero =>
    intro q v hit
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    exact .inl ((Counter.zero (moves := hints)).mp ok)
  | succ n ih =>
    cases t with
    | mate =>
      intro q v hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
      exact .inl ((Counter.zero (moves := hints)).mp ok)
    | fork es =>
      simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
      obtain ⟨⟨nonempty, cover⟩, branches⟩ := ok
      rw [rows] at le ⊢
      intro q v hit
      rcases List.mem_cons.mp hit with eq | later
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        refine .inr ⟨by omega, Replay.some_move (by simp [nonempty]), ?_⟩
        rw [if_neg (by simp [side])]
        intro a leg
        obtain ⟨⟨b,d,sub⟩, mem, eq⟩ := cover a ((mem_fastLegalMoves_iff _ _).mpr leg)
        change b = a at eq
        subst b
        exact Nat.lt_of_lt_of_le (by omega : 100 - 2*(n+1) < 100 - (2*n+1))
          (le _ _ (.tail _ (List.mem_flatMap.mpr ⟨(a,d,sub), mem, .head _⟩)))
      obtain ⟨⟨a,d,sub⟩, mem, after⟩ := List.mem_flatMap.mp later
      have below (u w) (h : (u,w) ∈ rows n (applyMove (applyMove p a) d) sub) : w ≤ r u :=
        le _ _ (.tail _ (List.mem_flatMap.mpr ⟨(a,d,sub), mem, .tail _ h⟩))
      rcases List.mem_cons.mp after with eq | child
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        have legal := Contact.legal_ok (branches (a,d,sub) mem).1.2
        refine .inr ⟨by omega, ⟨d, legal⟩, ?_⟩
        rw [if_pos (by simp [applyMove, side, Color.opponent])]
        obtain ⟨w, h, bound⟩ := rootRow n (applyMove (applyMove p a) d) sub
        exact ⟨d, legal, Nat.lt_of_lt_of_le (by omega) (below _ _ h)⟩
      exact ih (by simp [applyMove, side]) (branches _ mem).2 (by omega) below q v child

/-- A player may switch between proofs whenever their paths intersect. -/
def entries (plans : List Case) :=
  plans.flatMap fun x => rows x.depth x.position x.tree

def table (plans : List Case) := score (entries plans)

variable {plans : List Case}

theorem valid (ok : plans.all Case.check = true) : Valid .black (table plans) := by
  intro q yes
  obtain ⟨u, mem, eq⟩ := found (xs := entries plans) yes
  obtain ⟨x, member, hit⟩ := List.mem_flatMap.mp mem
  have pass := List.all_eq_true.mp ok x member
  simp only [Case.check, Case.paths, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_, early⟩, _⟩, side⟩, accepted⟩ := pass
  have covers (p v) (h : (p,v) ∈ rows x.depth x.position x.tree) : v ≤ table plans p :=
    stored (xs := entries plans) (List.mem_flatMap.mpr ⟨x, member, h⟩)
  have h := tree side accepted (by omega) covers _ _ hit
  have b : u.board = q.board := congrArg PositionKey.board eq
  have turn : u.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [Progress, Mate, IsCheckmate, HasLegalMove, b, turn,
    isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq] at h ⊢
  exact h

theorem reflect (ok : Valid .black r) : Valid .white (r ∘ pos) := by
  intro p yes
  rcases ok (pos p) yes with mat | ⟨small, has, path⟩
  · exact .inl ((mated (c := .white)).mp mat)
  refine .inr ⟨small, movable.mp has, ?_⟩
  have turn : (pos p).sideToMove = .black ↔ p.sideToMove = .white := by
    change p.sideToMove.opponent = Color.black ↔ _
    cases p.sideToMove <;> decide
  simp only [turn] at path
  split at path <;> rename_i h
  · rw [if_pos h]
    obtain ⟨d, leg, up⟩ := path
    refine ⟨move d, legal.mp (by simpa), ?_⟩
    simpa only [Function.comp_apply, ← apply_move, move_move] using up
  rw [if_neg h]
  intro a leg
  simpa only [Function.comp_apply, apply_move] using path (move a) (legal.mpr leg)

private theorem active (ok : Valid c r) (p : Position) (yes : 0 < r p) :
    ¬ IsDeadPosition p := by
  intro dead
  rcases ok p yes with mat | ⟨small, has, branch⟩
  · exact not_checkmate_of_deadPosition dead mat.1
  have path : ∃ m, IsLegalMove p m ∧ r p < r (applyMove p m) := by
    split at branch
    · exact branch
    obtain ⟨m, leg⟩ := has
    exact ⟨m, leg, branch _ leg⟩
  obtain ⟨m, leg, up⟩ := path
  apply active ok (applyMove p m) (Nat.lt_trans yes up)
  rintro ⟨q, line, mate⟩
  exact dead ⟨q, .step m leg line, mate⟩
termination_by 100 - r p
decreasing_by omega

def play (c : Color) (r : Lower) : Strategy c := fun s =>
  let p := s.position
  let now := r p
  .move (((fastLegalMoves p).find? fun m => decide (now < r (applyMove p m))).getD
    ⟨Square.a1, Square.a1, none⟩)

/-- Only keys with a strictly larger score could occur later on the
    winning line. Earlier repetitions of other keys are harmless. -/
theorem fromScore {s : GameState} (respects : Respects r) (ok : Valid c r)
    (early : s.halfMoveClock < r s.position) (time : 100 ≤ n + r s.position)
    (few : repetitionCount s < 3)
    (fresh : ∀ q, r s.position < r q → s.history.count (positionKey q) < 2) :
    ForcesBy c (play c r) s n := by
  refine Counter.byScore respects (active ok) ?_ early time few fresh
  intro t yes no
  obtain ⟨small, has, branch⟩ := (ok _ yes).resolve_left no
  refine ⟨small, has, ?_⟩
  split at branch <;> rename_i turn
  · rw [if_pos turn]
    simp only [play]
    cases h : (fastLegalMoves t.position).find? (fun m =>
        decide (r t.position < r (applyMove t.position m))) with
    | none =>
      obtain ⟨m, leg, up⟩ := branch
      exact (List.find?_eq_none.mp h m ((mem_fastLegalMoves_iff _ _).mpr leg) (decide_eq_true up)).elim
    | some m =>
      have up := List.find?_some h
      exact ⟨m, rfl, (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some h),
        of_decide_eq_true up⟩
  rw [if_neg turn]
  exact branch

theorem forces {s : GameState} (respects : Respects r) (ok : Valid c r)
    (le : 100 - n ≤ r s.position) (early : s.halfMoveClock + n < 100) (fresh : once s = true) :
    ForcesBy c (play c r) s n := by
  have few : repetitionCount s < 2 := count_lt fresh _
  exact fromScore respects ok (by omega) (by omega) (by omega) (fun _ _ => count_lt fresh _)

def black (plans : List Case) := play .black (table plans)
def white (plans : List Case) := play .white (table plans ∘ pos)

/-- Each original deadline holds for the same two players. -/
theorem both (checked : plans.all Case.check = true) (member : x ∈ plans) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black (black plans) (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white (white plans) (endOf x.split) (2*x.depth)) := by
  have ok := List.all_eq_true.mp checked x member
  have old := Finish.both ok
  simp only [Case.check, Case.paths, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    sameKey_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, fresh⟩, single⟩, clock⟩, early⟩, eq⟩, _⟩, _⟩ := ok
  have good := valid checked
  have resp : Respects (table plans) := same _
  obtain ⟨v, mem, le⟩ := rootRow x.depth x.position x.tree
  have bound : 100 - 2*x.depth ≤ table plans x.position := Nat.le_trans le
    (stored (xs := entries plans) (List.mem_flatMap.mpr ⟨x, member, mem⟩))
  refine ⟨⟨old.1.1, forces resp good bound early fresh⟩,
    old.2.1, forces (Reflect.respects resp) (reflect good) ?_ (clock ▸ early) single⟩
  exact Nat.le_trans bound (Nat.le_of_eq (resp _ _ eq.symm))

end SolveChess.Reflect.Split.Develop.Finish.Ranked
