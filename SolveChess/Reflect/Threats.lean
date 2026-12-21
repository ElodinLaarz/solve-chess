import SolveChess.Reflect.Advance
import SolveChess.Reflect.ReplayParts

/-! # Assemble defenses and wins from independent opening searches

Individual parts can be checked in separate Lean processes. The resulting
players are shared by all roots and remain free to switch continuations
wherever two searches reach the same position.
-/

namespace SolveChess.Reflect.Split.Develop.Threats

open Replay Finish

structure Hold where
  site : Part.Site
  graph : Part
  closed : graph.needs = .leaf
  checked : Part.check .white graph = true
  root : Part.Site.check [graph] site = true

def parts (xs : List Hold) := xs.map Hold.graph

private theorem tests (xs : List Hold) : ∀ a ∈ parts xs, Part.check .white a = true := by
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact x.checked

private theorem joined (xs : List Hold) : Part.links (parts xs) = true := by
  apply List.all_eq_true.mpr
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  simp [x.closed, Tree.all]

/-- This bound can be merged with any other checked opening defense. -/
def library (xs : List Hold) : OpeningReplay.Defense :=
  ⟨Part.bound (parts xs), Part.respects _, Part.closed (tests xs) (joined xs)⟩

private theorem free {ps : List Part} {a : Part} {p : Position}
    (mem : a ∈ ps) (zero : Part.bound [a] p = 0) : Part.bound ps p = 0 := by
  have le : Part.price ps (code p) ≤ Part.charge a.rows (code p) := by
    induction ps with
    | nil => contradiction
    | cons b ps ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.min_le_right _ _) (ih tail)
  simp only [Part.bound, Part.price] at zero
  unfold Part.bound
  omega

/-- One full-game strategy per color, valid for all clocks and histories. -/
theorem defend {xs : List Hold} (x : Hold) (mem : x ∈ xs) :
    ReachableState (endOf x.site.direct) ∧ ReachableState (endOf x.site.other) ∧
    ∀ n history,
      ForcesAtLeastDraw .black (Part.black (parts xs)) ⟨(endOf x.site.direct).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (Part.white (parts xs)) ⟨(endOf x.site.other).position,n,history⟩ := by
  have ok := x.root
  have here : x.graph ∈ parts xs := List.mem_map.mpr ⟨x, mem, rfl⟩
  have combined : Part.Site.check (parts xs) x.site = true := by
    simp only [Part.Site.check, Bool.and_eq_true, beq_iff_eq] at ok ⊢
    exact ⟨⟨ok.1.1, free here ok.1.2⟩, free here ok.2⟩
  exact (Part.both (tests xs) (joined xs) combined).2

structure Attack where
  plan : Case
  checked : plan.check = true
  early : Ranked.timely plan = true

/-- Keep the strongest score at a shared key. Materialize the map once,
    outside the strategy's position lookup. -/
private def index (xs : List (Nat × Nat)) : Std.HashMap Nat Nat :=
  xs.foldr (fun (k,v) t => t.insert k (max v (t.getD k 0))) ∅

private theorem index_eq (xs : List (Nat × Nat)) (k : Nat) :
    (index xs).getD k 0 = Ranked.lookup k xs := by
  induction xs with
  | nil => simp [index, Ranked.lookup]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    change ((index xs).insert u (max v ((index xs).getD u 0))).getD k 0 = _
    by_cases h : u = k
    · subst u
      simp [ih, Ranked.lookup]
    simp [Std.HashMap.getD_insert, h, ih, Ranked.lookup]

/-- Store the evaluated index, so repeatedly applying a curried score
    function cannot rebuild the table on every position. -/
structure Book where
  byKey : Std.HashMap Nat Nat

def prepare (xs : List Attack) : Book :=
  ⟨index ((Ranked.entries (xs.map Attack.plan)).map fun (p,v) => (code p,v))⟩

def Book.score (b : Book) : Bounds.Lower := fun p => b.byKey.getD (code p) 0

def scores (xs : List Attack) := (prepare xs).score

theorem scores_eq (xs : List Attack) : scores xs = Ranked.table (xs.map Attack.plan) := by
  funext p
  exact index_eq _ _

/-- The same strategies choose moves from the very first turn and meet
    all deadlines, including the move entering each checked tree. -/
theorem scored {xs : List Attack} (x : Attack) (mem : x ∈ xs) :
    Ranked.scored .black (scores xs) x.plan.direct (2*x.plan.depth) ∧
    Ranked.scored .white (scores xs ∘ pos) x.plan.split (2*x.plan.depth) := by
  rw [scores_eq]
  apply Ranked.before_scored (ps := xs.map Attack.plan) _ _ _ (List.mem_map.mpr ⟨x, mem, rfl⟩)
  · exact List.all_eq_true.mpr fun _ h => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
      exact y.checked
  · exact List.all_eq_true.mpr fun _ h => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
      exact y.early

/-- The same strategies choose moves from the very first turn and meet
    all deadlines, including the move entering each checked tree. -/
theorem win {xs : List Attack} (x : Attack) (mem : x ∈ xs) :
    Ranked.starts .black (scores xs) x.plan.direct (2*x.plan.depth) ∧
    Ranked.starts .white (scores xs ∘ pos) x.plan.split (2*x.plan.depth) := by
  have both := scored x mem
  exact ⟨both.1.1, both.2.1⟩

end SolveChess.Reflect.Split.Develop.Threats
