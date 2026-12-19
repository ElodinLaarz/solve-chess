import SolveChess.Horizon.Join

/-! # Reducing an opening frontier to individual clock bounds

Enumerate all attacking moves and the prescribed defenses. Transposed
paths may share one request if its clock is no larger than either actual
clock. To discharge that request, a proved upper bound must apply there.
-/

namespace SolveChess.Horizon

open Bounds Forward OpeningCertificate

def edges (c : Color) (d : Position → Move) (p : Position) : List Move :=
  if p.sideToMove = c then fastLegalMoves p else [d p]

/-- For discovery only. An entry asks for a defense starting at the
    indicated clock. No claims about reaching every entry are needed. -/
def paths (c : Color) (d : Position → Move) : Nat → GameState → List Row
  | 0, s => [⟨[], s.halfMoveClock⟩]
  | n + 1, s =>
    (edges c d s.position).flatMap fun m =>
      (paths c d n (stepState s m)).map fun r => { r with path := m :: r.path }

/-- Check the requested clock at every endpoint, including duplicate
    paths. Earlier automatic endings can add unnecessary obligations. -/
def lists (c : Color) (d : Position → Move) (requests : Table) : Nat → GameState → Bool
  | 0, s => (requests.find? s.position).any fun k => decide (k ≤ s.halfMoveClock)
  | n + 1, s => (edges c d s.position).all fun m => lists c d requests n (stepState s m)

/-- Only a separately checked strategy can answer the requests. -/
def answers (hi : Upper) (requests : Table) : Bool :=
  requests.entries.toList.all fun e => decide (hi e.position ≤ e.bound)

variable {c : Color} {d : Position → Move} {n : Nat} {s : GameState} {requests : Table}

theorem listed (h : lists c d requests n s = true) :
    AtCut c d n s (fun t => ∃ e ∈ requests.entries,
      positionKey e.position = positionKey t.position ∧ e.bound ≤ t.halfMoveClock) := by
  intro ms len legal follows going
  induction ms generalizing s n with
  | nil =>
    simp only [List.length_nil] at len
    cases len
    rw [lists, Option.any_eq_true] at h
    obtain ⟨k, found, le⟩ := h
    obtain ⟨e, mem, key, clock⟩ := Table.find?_mem found
    exact ⟨e, mem, key, clock.symm ▸ of_decide_eq_true le⟩
  | cons m ms ih =>
    cases len
    obtain ⟨⟨_, leg⟩, path⟩ := legal
    obtain ⟨chose, keeps⟩ := follows
    have edge : m ∈ edges c d s.position := by
      unfold edges
      split
      · exact (mem_fastLegalMoves_iff _ _).mpr leg
      · rename_i side
        exact List.mem_singleton.mpr (Action.move.inj (chose (opponent side))).symm
    rw [List.length_cons, lists] at h
    exact ih (List.all_eq_true.mp h m edge) rfl path keeps going

theorem lists_sound (h : lists c d requests n s = true) {hi : Upper}
    (respects : Respects hi) (done : answers hi requests = true) :
    AtCut c d n s (fun t => hi t.position ≤ t.halfMoveClock) := by
  intro ms len legal follows going
  obtain ⟨e, mem, key, le⟩ := listed h ms len legal follows going
  have bound := of_decide_eq_true
    (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr mem))
  rw [respects _ _ key] at bound
  exact Nat.le_trans bound le

/-- Apply the cut check to a playable pair of bounds. -/
theorem close (base : Defenses) (holds : Holds c d n s.position)
    (checked : lists c d requests n s = true)
    (done : answers (base.bound c) requests = true) :
    ForcesAtLeastDraw c.opponent (splice s n c d (resume c (base.bound c))) s :=
  holds.continueWith (base.valid c) (lists_sound checked (base.respects c) done)

end SolveChess.Horizon
