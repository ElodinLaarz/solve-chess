import Std

/-! # Lower bounds on the number of distinct replies

Each row lists possible destinations for one attack. A group costs at
least k if no k-1 keys hit every row. Costs add across groups if no
key is shared by different groups. The certificate generator chooses
the groups, but this checker recomputes both conditions.
-/

namespace SolveChess.ReplyCover

abbrev Rows := List (List Nat)

def Hits (keys : List Nat) (rows : Rows) : Prop :=
  ∀ row ∈ rows, ∃ k ∈ row, k ∈ keys

/-- Every cover must choose some key from the first row. -/
def impossible : Nat → Rows → Bool
  | 0, rows => !rows.isEmpty
  | _+1, [] => false
  | n+1, row :: rest =>
    row.all fun k => impossible n (rest.filter fun r => !r.contains k)

theorem need {rows : Rows} {n : Nat} {keys : List Nat}
    (pass : impossible n rows = true) (hit : Hits keys rows) : n < keys.length := by
  induction n generalizing rows keys with
  | zero =>
    cases rows with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨_, _, mem⟩ := hit r (.head _)
      exact List.length_pos_of_mem mem
  | succ n ih =>
    cases rows with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨k, first, used⟩ := hit r (.head _)
      have next := List.all_eq_true.mp pass k first
      have tail : Hits (keys.erase k) (rs.filter fun row => !row.contains k) := by
        intro row mem
        obtain ⟨member, no⟩ := List.mem_filter.mp mem
        obtain ⟨j, inside, present⟩ := hit row (.tail _ member)
        have ne : j ≠ k := by
          rintro rfl
          simp at no
          exact no inside
        exact ⟨j, inside, (List.mem_erase_of_ne ne).mpr present⟩
      have h := ih next tail
      rw [List.length_erase_of_mem used] at h
      omega

structure Group where
  cost : Nat
  rows : Rows

def Group.check (g : Group) := decide (0 < g.cost) && impossible (g.cost - 1) g.rows

def mark (seen : Std.HashSet Nat) (keys : List Nat) :=
  keys.foldl (fun s k => s.insert k) seen

private theorem marked {k : Nat} {seen : Std.HashSet Nat} {keys : List Nat} :
    k ∈ mark seen keys ↔ k ∈ seen ∨ k ∈ keys := by
  induction keys generalizing seen with
  | nil => simp [mark]
  | cons a as ih =>
    change k ∈ mark (seen.insert a) as ↔ _
    rw [ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    grind

/-- Check disjointness between groups, allowing overlap within each group. -/
def passes : List Group → Std.HashSet Nat → Bool
  | [], _ => true
  | g :: gs, seen =>
    let keys := g.rows.flatten
    g.check && (keys.all fun k => !seen.contains k) && passes gs (mark seen keys)

def total (gs : List Group) := (gs.map Group.cost).sum

private theorem splitCount (ks : List Nat) (f : Nat → Bool) :
    (ks.filter f).length + (ks.filter fun k => !f k).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons a as ih =>
    cases h : f a <;> simp [h] <;> omega

theorem lower {gs : List Group} {seen : Std.HashSet Nat} {keys : List Nat}
    (ok : passes gs seen = true) (hit : ∀ g ∈ gs, Hits keys g.rows) :
    total gs ≤ (keys.filter fun k => !seen.contains k).length := by
  induction gs generalizing seen with
  | nil => exact Nat.zero_le _
  | cons g rest ih =>
    rw [passes] at ok
    obtain ⟨pair, tail⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨valid, clear⟩ := (Bool.and_eq_true _ _).mp pair
    have restCost := ih tail (fun h mem => hit h (.tail _ mem))
    let own := fun k => g.rows.flatten.contains k
    let unused := keys.filter fun k => !seen.contains k
    have pay : Hits (unused.filter own) g.rows := by
      intro row inside
      obtain ⟨k, found, used⟩ := hit g (.head _) row inside
      have mem := List.mem_flatten.mpr ⟨row, inside, found⟩
      exact ⟨k, found, List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨used, List.all_eq_true.mp clear k mem⟩, List.contains_iff_mem.mpr mem⟩⟩
    have price := need ((Bool.and_eq_true _ _).mp valid).2 pay
    have divide := splitCount unused own
    have eq : (keys.filter fun k => !(mark seen g.rows.flatten).contains k) =
        unused.filter fun k => !own k := by
      unfold unused own
      rw [List.filter_filter]
      apply List.filter_congr
      intro k _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        Std.HashSet.contains_iff_mem, marked, List.contains_iff_mem, not_or, and_comm]
    rw [eq] at restCost
    change g.cost + total rest ≤ unused.length
    omega

end SolveChess.ReplyCover
