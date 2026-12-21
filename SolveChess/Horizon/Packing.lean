import SolveChess.Horizon.Replies
import SolveChess.Contact.Policy

/-! # A lower bound on the size of a reply table

Choose attacks from the fixed internal rows. Each selected attack
must leave no way back to those rows. Label every possible successor
key by its attack index. If different attacks share any key, no single
labeling can pass. Every successful exit table needs at least one row
per selected attack, even if the defender changes every reply.
-/

namespace SolveChess.Horizon.Packing

open Bounds Frozen

structure Attack where
  source : Nat
  move : Move

abbrev Labels := PositionKey → Nat

def needed (home : Table) (label : Labels) (i : Nat) (e : Entry) (m : Move) : Bool :=
  okMove e.position m &&
    let p := applyMove e.position m
    let k := tick e.position e.bound m
    (fastLegalMoves p).all fun d =>
      let q := applyMove p d
      !Replies.listed home q (tick p k d) && label (positionKey q) == i

def check (home : Table) (label : Labels) (rows : Array Attack) : Bool :=
  (List.range rows.size).all fun i =>
    rows[i]?.any fun a =>
      home.entries[a.source]?.any fun e => needed home label i e a.move

variable {home exits : Table} {c : Color} {rows : Array Attack} {label : Labels}

private theorem count {xs ys : List Nat} (diff : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp diff
    have mem : a ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    have le := ih tail rest
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at le
    simp only [List.length_cons]
    omega

/-- The labels can come from an untrusted hash index. The conclusion
    quantifies over arbitrary exit tables, including different clocks,
    different paths, different replies and different indexes. -/
theorem lower (packed : check home label rows = true)
    (cover : Replies.check c home exits = true) : rows.size ≤ exits.entries.size := by
  let used := exits.entries.toList.map fun e => label (positionKey e.position)
  have sub : List.range rows.size ⊆ used := by
    intro i hi
    obtain ⟨a, _, ok⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp packed i hi)
    obtain ⟨e, he, checked⟩ := (Option.any_eq_true _ _).mp ok
    have mem : e ∈ home.entries := Array.mem_of_getElem? he
    have row := (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp cover e (Array.mem_toList_iff.mpr mem))
    obtain ⟨attack, all⟩ := (Bool.and_eq_true _ _).mp checked
    have reply := List.all_eq_true.mp row.2 a.move
      ((mem_fastLegalMoves_iff _ _).mpr (Contact.legal_ok attack))
    obtain ⟨d, legal, hit⟩ := List.any_eq_true.mp reply
    obtain ⟨outside, mine⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp all d legal)
    simp only [Bool.not_eq_true', ← Bool.not_eq_true] at outside
    have out := ((Bool.or_eq_true _ _).mp hit).resolve_left outside
    obtain ⟨_, found, _⟩ := Replies.listed_iff.mp out
    obtain ⟨x, hx, key, _⟩ := Table.find?_mem found
    exact List.mem_map.mpr ⟨x, Array.mem_toList_iff.mpr hx, by rw [key]; exact eq_of_beq mine⟩
  simpa [used] using count List.nodup_range sub

end SolveChess.Horizon.Packing
