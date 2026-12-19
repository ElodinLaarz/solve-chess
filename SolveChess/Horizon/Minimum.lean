import SolveChess.Horizon.Return

/-! # One continuation per retained position key -/

namespace SolveChess.Horizon

open Bounds Frozen

variable {c : Color} {g : Strategy c.opponent} {n : Nat} {s : GameState}

/-- The smallest clock at a given key gives the attacker the
    greatest freedom. Any tied representative gives the same test. -/
structure Minimum (c : Color) (g : Strategy c.opponent) (n : Nat) (s : GameState) : Prop where
  kept : Kept c g n s
  least : ∀ t, Kept c g n t → positionKey t.position = positionKey s.position →
    s.halfMoveClock ≤ t.halfMoveClock

theorem Kept.minimum (seen : Kept c g n s) :
    ∃ t, Minimum c g n t ∧ positionKey t.position = positionKey s.position ∧
      t.halfMoveClock ≤ s.halfMoveClock := by
  generalize eq : s.halfMoveClock = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    by_cases low : ∃ u, Kept c g n u ∧ positionKey u.position = positionKey s.position ∧
        u.halfMoveClock < k
    · obtain ⟨u, before, same, lt⟩ := low
      obtain ⟨t, minimal, key, le⟩ := ih _ lt before rfl
      exact ⟨t, minimal, key.trans same, Nat.le_trans le (Nat.le_of_lt lt)⟩
    refine ⟨s, ⟨seen, fun t prior key => ?_⟩, rfl, Nat.le_of_eq eq⟩
    rw [eq]
    exact Nat.le_of_not_lt fun lt => low ⟨_, prior, key, lt⟩

def Clear (c : Color) (g : Strategy c.opponent) (n : Nat) : Prop :=
  ∀ s, Minimum c g n s → wins noKeys c s.position s.halfMoveClock ≠ true

theorem Clear.reduced (ok : Clear c g n) : Reduced c g n := by
  intro s seen _ win
  obtain ⟨t, light, eq, bound⟩ := seen.minimum
  rw [← wins_congr eq] at win
  exact ok t light (wins_mono win bound (fun _ free => free))

theorem clear_iff (guarded : Guards c g n initialState) :
    Clear c g n ↔ ∃ f, ForcesAtLeastDraw c.opponent f initialState ∧ Agrees c g f n := by
  rw [← reduced_iff guarded]
  exact ⟨Clear.reduced, fun good _ light => good.all guarded light.kept (Nat.le_refl _)⟩

theorem clear_of_bounds (guarded : Guards c g n initialState) {hi : Upper}
    (ok : ∀ p, UpperOK noKeys c hi p)
    (covered : ∀ s, Minimum c g n s → hi s.position ≤ s.halfMoveClock) :
    Clear c g n := by
  intro s light
  have safe := (light.kept.guard guarded (Nat.le_refl _)).safe
  exact Bool.eq_false_iff.mp (upper_sound noKeys c ok (covered s light) safe)

theorem Guards.shorten {k : Nat} (h : Guards c g n s) (le : k ≤ n) : Guards c g k s := by
  induction k generalizing s n with
  | zero => exact h.safe
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨h.safe, fun live => ?_⟩
      have next := h.2 live
      split at next <;> rename_i turn
      · rw [if_pos turn]
        exact fun m leg => ih (next m leg) (by omega)
      rw [if_neg turn]
      obtain ⟨m, play, leg, rest⟩ := next
      exact ⟨m, play, leg, ih rest (by omega)⟩

end SolveChess.Horizon
