import SolveChess.Phase
import SolveChess.Defense

/-! # From local clock bounds to phase covers

Below clock 100 we only need the following implications for nonterminal
moves. They are independent of the representation of a table or rule.
The predicates at a reset depend on its destination alone.
-/

namespace SolveChess.Phase

open Frozen

variable {c : Color}

/-- To keep a win, mate or reach a winning clock before a draw claim. -/
def Raises (c : Color) (lo : Position → Nat) (p : Position) (m : Move) : Prop :=
  (if resetsHalfMoveClock p m then 0 < lo (applyMove p m)
   else lo p < lo (applyMove p m) ∧ lo p ≤ 99) ∨ Mate c (applyMove p m)

/-- One attacking move or every defensive reply must preserve a win. -/
def LowerStep (c : Color) (lo : Position → Nat) : Prop :=
  ∀ p, 0 < lo p → ¬ Mate c p → HasLegalMove p ∧ ¬ OnlyNonAdjacentKings p.board ∧
    (if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ Raises c lo p m
     else ∀ m, IsLegalMove p m → Raises c lo p m)

/-- To stop an attack, avoid mate and reach a held clock or a claim. -/
def Holds (c : Color) (hi : Position → Nat) (p : Position) (m : Move) : Prop :=
  (if resetsHalfMoveClock p m then hi (applyMove p m) = 0
   else 99 ≤ hi p ∨ hi (applyMove p m) ≤ hi p + 1) ∧ ¬ Mate c (applyMove p m)

/-- Every attacking move must fail. The defender needs just one reply. -/
def UpperStep (c : Color) (hi : Position → Nat) : Prop :=
  ∀ p, hi p < 100 → HasLegalMove p → ¬ OnlyNonAdjacentKings p.board →
    (if p.sideToMove = c then ∀ m, IsLegalMove p m → Holds c hi p m
     else ∃ m, IsLegalMove p m ∧ Holds c hi p m)

private theorem mate_phase {exit : Position → Prop} {p : Position} (mate : Mate c p) :
    ∀ n, phase c exit n p
  | 0 => mate
  | _ + 1 => by
    rw [phase]
    exact .inl mate

/-- The positions a lower table claims, together with the mates. -/
def Claimed (c : Color) (lo : Position → Nat) (p : Position) : Prop := 0 < lo p ∨ Mate c p

/-- The positions an upper table holds at clock zero. -/
def Held (c : Color) (hi : Position → Nat) (p : Position) : Prop := hi p = 0 ∧ ¬ Mate c p

/-- Resets preserve a positive bound or win by immediate mate. -/
theorem phase_of_lower {lo : Position → Nat} (ok : LowerStep c lo) (n k : Nat) (p : Position)
    (sum : n + k = 100) (h : k < lo p) (live : k < 100) : phase c (Claimed c lo) n p := by
  induction n generalizing k p with
  | zero => omega
  | succ n ih =>
    have step (m : Move) (keeps : Raises c lo p m) :
        if resetsHalfMoveClock p m then Claimed c lo (applyMove p m)
        else phase c (Claimed c lo) n (applyMove p m) := by
      rcases keeps with cond | mate
      · by_cases reset : resetsHalfMoveClock p m = true
        · rw [if_pos reset] at cond ⊢
          exact .inl cond
        · rw [if_neg reset] at cond ⊢
          exact ih (k + 1) _ (by omega) (by omega) (by omega)
      · split
        · exact .inr mate
        · exact mate_phase mate _
    rw [phase]
    dsimp only
    by_cases mate : Mate c p
    · exact .inl mate
    obtain ⟨moves, pieces, next⟩ := ok p (by omega) mate
    refine .inr ⟨moves, pieces, ?_⟩
    by_cases turn : p.sideToMove = c
    · rw [if_pos turn] at next ⊢
      obtain ⟨m, hm, keeps⟩ := next
      exact ⟨m, hm, step m keeps⟩
    · rw [if_neg turn] at next ⊢
      exact fun m hm => step m (next m hm)

/-- A checked upper table stops each bounded phase, even if every reset
    outside its own clock-zero entries counts for the attacker. -/
theorem no_phase_of_upper {hi : Position → Nat} (ok : UpperStep c hi) (n k : Nat)
    (p : Position) (sum : n + k = 100) (h : hi p ≤ k) (nm : ¬ Mate c p) :
    ¬ phase c (fun r => ¬ Held c hi r) n p := by
  induction n generalizing k p with
  | zero => exact nm
  | succ n ih =>
    have step (m : Move) (stops : Holds c hi p m) :
        ¬ (if resetsHalfMoveClock p m then ¬ Held c hi (applyMove p m)
           else phase c (fun r => ¬ Held c hi r) n (applyMove p m)) := by
      obtain ⟨cond, nomate⟩ := stops
      by_cases reset : resetsHalfMoveClock p m = true
      · rw [if_pos reset] at cond ⊢
        exact fun nh => nh ⟨cond, nomate⟩
      · rw [if_neg reset] at cond ⊢
        rcases cond with late | near
        · obtain rfl : n = 0 := by omega
          exact nomate
        · exact ih (k + 1) _ (by omega) (by omega) nomate
    intro ph
    rw [phase] at ph
    dsimp only at ph
    rcases ph with mate | ⟨moves, pieces, next⟩
    · exact nm mate
    have cond := ok p (by omega) moves pieces
    by_cases turn : p.sideToMove = c
    · rw [if_pos turn] at next cond
      obtain ⟨m, hm, good⟩ := next
      exact step m (cond m hm) good
    · rw [if_neg turn] at next cond
      obtain ⟨m, hm, stops⟩ := cond
      exact step m stops (next m hm)

/-- A positive lower bound gives a cover including any unlisted mates. -/
theorem attackCover_of_lower {lo : Position → Nat} (ok : LowerStep c lo) {p : Position}
    (h : 0 < lo p) : AttackCover c p :=
  ⟨Claimed c lo, .inl h, fun q hq => hq.elim
    (fun pos => phase_of_lower ok 100 0 q rfl pos (by decide)) (fun mate => mate_phase mate _)⟩

/-- Non-mated positions with upper bound zero form a defense cover. -/
theorem defenseCover_of_upper {hi : Position → Nat} (ok : UpperStep c hi) {p : Position}
    (h : hi p = 0) (nm : ¬ Mate c p) : DefenseCover c p :=
  ⟨Held c hi, ⟨h, nm⟩, fun q hq => no_phase_of_upper ok 100 0 q rfl (Nat.le_of_eq hq.1) hq.2⟩

/-- A valid defense table also covers its bare-king exits. -/
private theorem safe {t : Defense.Table} (ok : Defense.Valid c.opponent t) {q : Position}
    (next : Defense.Next t q) : ¬ Mate c q := by
  intro mate
  rcases next with covered | bare
  · have turn : q.sideToMove = c.opponent := by rw [← mate.2, Color.opponent_opponent]
    have v := ok.at_lookup covered
    rw [Defense.ValidAt.eq_def, if_pos turn] at v
    cases hm : Defense.lookup t q <;> rw [hm] at v
    · exact v.1 mate.1.1
    · exact mate.1.2 ⟨_, v.1⟩
  · exact not_checkmate_of_deadPosition bare.dead mate.1

/-- A successful finite defense check supplies the cover itself. Use
    upper bound zero for its rows and bare-king exits, 150 elsewhere. -/
theorem defenseCover_of_check {t : Defense.Table} {p : Position}
    (pass : Defense.check c.opponent t p = true) : DefenseCover c p := by
  obtain ⟨start, valid⟩ := of_decide_eq_true pass
  let hi := fun q => if Defense.Next t q then 0 else 150
  have zero (q) (h : Defense.Next t q) : hi q = 0 := if_pos h
  refine defenseCover_of_upper ?_ (zero p (.inl start)) (safe valid (.inl start))
  intro q relevant moves pieces
  have inside : Defense.Next t q := by
    by_cases h : Defense.Next t q
    · exact h
    · simp [hi, h] at relevant
  have v := valid.at_lookup (inside.resolve_right pieces)
  have holds (m : Move) (h : Defense.Next t (applyMove q m)) : Holds c hi q m := by
    refine ⟨?_, safe valid h⟩
    rw [zero _ h]
    split
    · rfl
    · exact .inr (Nat.zero_le _)
  split
  · rename_i turn
    have opp : q.sideToMove ≠ c.opponent := turn ▸ Color.self_ne_opponent _
    rw [Defense.ValidAt.eq_def, if_neg opp] at v
    exact fun m hm => holds m (v.2 m hm)
  · rename_i turn
    have side : q.sideToMove = c.opponent := by
      cases c <;> cases h : q.sideToMove <;> first | rfl | exact (turn h).elim
    rw [Defense.ValidAt.eq_def, if_pos side] at v
    cases hm : Defense.lookup t q <;> rw [hm] at v
    · exact (v.2 moves).elim
    · exact ⟨_, v.1, holds _ v.2⟩

end SolveChess.Phase
