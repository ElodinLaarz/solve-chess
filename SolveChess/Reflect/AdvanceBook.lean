import SolveChess.Reflect.InterceptPlay
import SolveChess.Reflect.Guided

/-! # Exact requests for a batch of chosen replies

Keep one actual history pair per outstanding attack. A skipped attack
must start a checked win or coincide with a retained attack at the
same clock, with fresh histories on both sides of the transfer.
-/

namespace SolveChess.Reflect.Split.Develop.AdvanceBook

open Bounds Horizon Frozen Intercept

structure Reply where
  first : Move
  tail : List Move
  reply : Move
  witness : List Move
  wins : List (Move × Threats.Attack)
  shared : List (Move × Nat × Move)

def Reply.direct (x : Reply) := directLine 4 x.first x.tail
def Reply.other (x : Reply) := splitLine 4 x.first x.tail
def Reply.left (x : Reply) := stepState (endOf x.direct) x.reply
def Reply.right (x : Reply) := stepState (endOf x.other) (move x.reply)

def Reply.usable (x : Reply) : Prop :=
  Uses .white (endOf x.direct) x.reply ∧ Uses .black (endOf x.other) (move x.reply)

def Reply.need (x : Reply) (a : Move) : Prop :=
  Safe .white (stepState x.left a) ∨ Safe .black (stepState x.right (move a))

def Reply.attacks (x : Reply) := fastLegalMoves x.left.position

def Reply.pending (x : Reply) :=
  x.attacks.filter fun a =>
    !(x.wins.map Prod.fst).contains a && !(x.shared.map Prod.fst).contains a

def Reply.prepared (x : Reply) : Bool :=
  Intercept.ready .white x.direct x.reply x.witness &&
  Intercept.ready .black x.other (move x.reply) (x.witness.map move) &&
  together x.left x.right

def same (s t : GameState) : Bool :=
  Reuse.unique s && Reuse.unique t && s.halfMoveClock == t.halfMoveClock &&
    sameKey (positionKey s.position) (positionKey t.position)

def sharedWith (xs : List Reply) (x : Reply) (a : Move) (i : Nat) (b : Move) : Bool :=
  match xs[i]? with
  | none => false
  | some y =>
    y.pending.contains b &&
    same (stepState x.left a) (stepState y.left b) &&
    same (stepState x.right (move a)) (stepState y.right (move b))

def accounts (xs : List Reply) (x : Reply) : Bool :=
  (x.wins.all fun (a,win) => (x.direct ++ [x.reply, a]) == win.plan.direct.dropLast) &&
  (x.shared.all fun (a,i,b) => sharedWith xs x a i b)

variable {x : Reply} {xs : List Reply} {s t : GameState} {a : Move}

private theorem transfer (c : Color) (ok : same s t = true) :
    Safe c s ↔ Safe c t := by
  simp only [same, Bool.and_eq_true, sameKey_iff, beq_iff_eq] at ok
  obtain ⟨⟨⟨one,two⟩,clock⟩,eq⟩ := ok
  rw [safe_iff, safe_iff, once_test (Reuse.once_of_unique one),
    once_test (Reuse.once_of_unique two), clock, wins_congr eq]

private theorem free (w : Threats.Attack)
    (eq : x.direct ++ [x.reply, a] = w.plan.direct.dropLast) : x.need a := by
  have h := (Threats.defendAttacks (xs := [w]) w (by simp)).2.2
  have reached : stepState x.left a = endOf w.plan.direct.dropLast := by
    rw [← eq]
    simp [Reply.left, endOf]
  apply Or.inl
  rw [reached]
  exact ⟨_,(h _ _).1⟩

def Pending (xs : List Reply) : Prop := ∀ x ∈ xs, ∀ a ∈ x.pending, x.need a

private theorem reused {i : Nat} {b : Move}
    (ok : sharedWith xs x a i b = true) (paid : Pending xs) : x.need a := by
  unfold sharedWith at ok
  split at ok
  · contradiction
  next y mem =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at ok
    obtain ⟨⟨kept,direct⟩,other⟩ := ok
    have h := paid y (List.mem_of_getElem? mem) b kept
    exact h.imp (transfer _ direct).mpr (transfer _ other).mpr

/-- This equivalence concerns strategies using the specified moves.
    An alternative move can have a different value. -/
theorem exact_requests (legal : xs.all Reply.prepared = true)
    (paid : xs.all (accounts xs) = true) :
    (∀ x ∈ xs, x.usable) ↔ Pending xs := by
  have result (x : Reply) (mem : x ∈ xs) : x.usable ↔ EitherOrder x.left x.right := by
    have ok := List.all_eq_true.mp legal x mem
    simp only [Reply.prepared, Bool.and_eq_true] at ok
    exact exact_pair (Intercept.prepared ok.1.1) (Intercept.prepared ok.1.2) ok.2
  constructor
  · intro all x mem a ha
    have h := (List.mem_filter.mp ha).1
    exact (result x mem).mp (all x mem) a ((mem_fastLegalMoves_iff _ _).mp h)
  intro rest x mem
  apply (result x mem).mpr
  intro a leg
  have ok := List.all_eq_true.mp paid x mem
  simp only [accounts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  by_cases won : a ∈ x.wins.map Prod.fst
  · obtain ⟨⟨_,w⟩,hw,rfl⟩ := List.mem_map.mp won
    exact free w (ok.1 _ hw)
  by_cases shared : a ∈ x.shared.map Prod.fst
  · obtain ⟨⟨_,i,b⟩,hb,rfl⟩ := List.mem_map.mp shared
    exact reused (i := i) (b := b) (ok.2 _ hb) rest
  apply rest x mem a
  simp [Reply.pending, Reply.attacks, mem_fastLegalMoves_iff, leg, won, shared]

end SolveChess.Reflect.Split.Develop.AdvanceBook
