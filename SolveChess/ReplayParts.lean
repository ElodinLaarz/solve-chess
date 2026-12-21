import SolveChess.Replay
import SolveChess.BoundPlay

/-! # Assemble independently checked parts of a defense

Each part stores local clock thresholds and a separate tree of requests.
Checking a part generates the legal moves using just these two trees.
The final check compares numbers. A requested key can be supplied by
any part, even another part that depends on the first one.

There is no induction on the dependency graph. The least threshold at
each key has an owner, and that owner's local condition still holds
after assembly. This gives one global upper bound. The ordinary chess
termination proof handles repetition, claims and automatic endings.
-/

namespace SolveChess.Replay

open Bounds Frozen

structure Part where
  rows : Tree
  needs : Tree

namespace Part

/-- The move check never reads the other parts. -/
def check (c : Color) (a : Part) : Bool :=
  a.rows.all (Tree.upperEntry c (a.needs.upper noRule) a.rows)

/-- Missing entries make no claim. The cap is also needed for untrusted
    inputs whose stored thresholds exceed the automatic draw boundary. -/
def charge (t : Tree) (k : Nat) := min ((t.find k).getD 150) 150

def price : List Part → Nat → Nat
  | [], _ => 150
  | a :: ps, k => min (charge a.rows k) (price ps k)

/-- Some requests can be left for a provider outside this group. -/
def links (ps : List Part) (outside : Tree := .leaf) : Bool :=
  ps.all fun a => a.needs.all fun k n =>
    decide (min (price ps k) (charge outside k) ≤ n)

def bound (ps : List Part) : Upper := fun p => price ps (code p)

def beside (ps : List Part) (rule : Upper) : Upper :=
  fun p => min (bound ps p) (rule p)

variable {c : Color} {p : Position} {ps : List Part} {outside : Tree}
  {a : Part} {rule : Upper}

theorem respects (ps : List Part) : Respects (bound ps) := by
  intro p q h
  simp only [bound, code, h]

theorem beside_respects (ps : List Part) (r : Respects rule) :
    Respects (beside ps rule) := by
  intro p q h
  simp only [beside, respects ps p q h, r p q h]

private theorem price_le (ps : List Part) (k : Nat) : price ps k ≤ 150 := by
  cases ps with
  | nil => exact Nat.le_refl _
  | cons _ _ => exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)

private theorem cheaper (mem : a ∈ ps) (k : Nat) :
    price ps k ≤ charge a.rows k := by
  induction ps with
  | nil => contradiction
  | cons x ps ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_right _ _) (ih tail)

private theorem owner {k : Nat} (small : price ps k < 150) :
    ∃ a ∈ ps, price ps k = charge a.rows k := by
  induction ps with
  | nil => exact (Nat.lt_irrefl _ small).elim
  | cons a ps ih =>
    simp only [price] at small ⊢
    by_cases le : charge a.rows k ≤ price ps k
    · exact ⟨a, List.mem_cons_self, Nat.min_eq_left le⟩
    rw [Nat.min_eq_right (by omega : price ps k ≤ charge a.rows k)] at small ⊢
    obtain ⟨x, mem, eq⟩ := ih small
    exact ⟨x, List.mem_cons_of_mem _ mem, eq⟩

private theorem needs_le (joined : links ps outside = true)
    (paid : ∀ q, rule q ≤ charge outside (code q)) (mem : a ∈ ps) (q : Position) :
    beside ps rule q ≤ a.needs.upper noRule q := by
  rw [Tree.upper_eq]
  have cap := price_le ps (code q)
  have le := paid q
  simp only [beside, bound, noRule]
  cases h : a.needs.find (code q) with
  | none => simp only [Option.getD_none]; omega
  | some n =>
    unfold links at joined
    have passes := List.all_eq_true.mp joined a mem
    have hit := Tree.all_spec passes (code q, n) (Tree.find_mem h)
    have ok : min (price ps (code q)) (charge outside (code q)) ≤ n := of_decide_eq_true hit
    simp only [Option.getD_some]
    omega

/-- The least threshold at a key must actually be found in the
    owner's tree. Membership in an untrusted tree alone would not do. -/
private theorem local_ok (tested : check c a = true) (small : charge a.rows (code p) < 150) :
    UpperOK noKeys c (a.rows.upper (a.needs.upper noRule)) p := by
  cases h : a.rows.find (code p) with
  | none => simp [charge, h] at small
  | some n =>
    have ok := Tree.all_spec tested _ (Tree.find_mem h)
    obtain ⟨roundTrip, good⟩ := (Bool.and_eq_true _ _).mp ok
    have same : positionKey (decode (code p)) = positionKey p :=
      keyCode_inj (Nat.eq_of_beq_eq_true roundTrip)
    exact (upperOK_congr (a.rows.upper_respects (a.needs.upper_respects noRule_respects))
      same).mp (upperB_sound good)

/-- Unpaid requests remain explicit hypotheses. A collection can be
    checked before its provider has been found. -/
theorem assemble (tested : ∀ a ∈ ps, check c a = true)
    (joined : links ps outside = true)
    (valid : ∀ q, UpperOK noKeys c rule q)
    (paid : ∀ q, rule q ≤ charge outside (code q)) (p : Position) :
    UpperOK noKeys c (beside ps rule) p := by
  by_cases prev : rule p ≤ bound ps p
  · exact upperOK_mono (Nat.min_eq_right prev) (fun _ => Nat.min_le_right _ _) (valid p)
  have less : bound ps p < rule p := Nat.lt_of_not_ge prev
  have here : beside ps rule p = price ps (code p) := Nat.min_eq_left (Nat.le_of_lt less)
  by_cases small : price ps (code p) < 150
  case neg => exact .inl (by rw [here]; omega)
  obtain ⟨a, mem, best⟩ := owner small
  have below (q : Position) :
      beside ps rule q ≤ a.rows.upper (a.needs.upper noRule) q := by
    rw [Tree.upper_eq]
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans (cheaper mem _) (Nat.min_le_left _ _)), needs_le joined paid mem q⟩
  refine upperOK_mono (Nat.le_antisymm (below p) ?_) below
    (local_ok (tested a mem) (best ▸ small))
  rw [Tree.upper_eq, here, best]
  unfold charge at *
  omega

/-- In particular, the final defense needs no external witness. -/
theorem closed (tested : ∀ a ∈ ps, check c a = true) (joined : links ps = true) :
    ∀ p, UpperOK noKeys c (bound ps) p := by
  have good := assemble tested joined (noRule_ok c) (fun _ => by simp [charge, noRule, Tree.find])
  have eq : beside ps noRule = bound ps := by
    funext p
    exact Nat.min_eq_left (price_le ps (code p))
  rw [eq] at good
  exact good

def player (c : Color) (ps : List Part) (s : GameState) : Strategy c.opponent :=
  defend noKeys c (bound ps) (claimLimit s)

theorem safe {s : GameState} (tested : ∀ a ∈ ps, check c a = true)
    (joined : links ps = true) (atRoot : bound ps s.position ≤ s.halfMoveClock)
    (live : ¬ Mate c s.position) :
    ForcesAtLeastDraw c.opponent (player c ps s) s :=
  defend_safe (closed tested joined) (fun _ h => by contradiction) atRoot live

def draw {s : GameState} {w b : List Part}
    (wc : ∀ a ∈ w, check .white a = true) (wj : links w = true)
    (bc : ∀ a ∈ b, check .black a = true) (bj : links b = true)
    (wh : bound w s.position ≤ s.halfMoveClock) (bh : bound b s.position ≤ s.halfMoveClock)
    (wn : ¬ Mate .white s.position) (bn : ¬ Mate .black s.position) :
    SolutionFrom s :=
  Bounds.draw (closed wc wj) (closed bc bj) wh bh wn bn

end Part
end SolveChess.Replay
