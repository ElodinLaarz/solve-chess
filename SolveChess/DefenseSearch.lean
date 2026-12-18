import SolveChess.Defense

/-! # Greatest fixed point inside a finite candidate region

Each round drops positions from which the defender cannot stay in the
current region (or reach bare kings). Reconsider every remaining position
after a deletion. Only choose the final prescriptions once the set stabilizes.
-/

namespace SolveChess.Defense

/-- Coverage compares sets of position keys, ignoring row order and moves. -/
def Within (a b : Table) : Prop := ∀ p, Covers a p → Covers b p

theorem Within.trans {a b d : Table} (h : Within a b) (k : Within b d) : Within a d :=
  fun p hp => k p (h p hp)

theorem ValidAt.enlarge {c : Color} {a b : Table} {p : Position} {m : Option Move}
    (h : ValidAt c a p m) (sub : Within a b) : ValidAt c b p m := by
  have next (q : Position) (hq : Next a q) : Next b q := hq.imp_left (sub q)
  unfold ValidAt at h ⊢
  split
  · rename_i side
    rw [if_pos side] at h
    cases m with
    | none => exact h
    | some _ => exact ⟨h.1, next _ h.2⟩
  · rename_i side
    rw [if_neg side] at h
    exact ⟨h.1, fun m hm => next _ (h.2 m hm)⟩

/-- Pick the first legal move leading back into the region or to bare kings. -/
def pick (c : Color) (t : Table) (p : Position) : Option Move :=
  if p.sideToMove = c then
    (legalMoves p).find? (fun m => decide (Next t (applyMove p m)))
  else none

/-- If any prescription works at this position, the search finds one. -/
theorem pick_valid {c : Color} {t : Table} {p : Position} {m : Option Move}
    (h : ValidAt c t p m) : ValidAt c t p (pick c t p) := by
  unfold ValidAt at h ⊢
  unfold pick
  by_cases side : p.sideToMove = c
  · rw [if_pos side] at h
    rw [if_pos side, if_pos side]
    cases found : (legalMoves p).find? (fun m => decide (Next t (applyMove p m))) with
    | none =>
      cases m with
      | none => exact h
      | some m =>
        have mem := (mem_legalMoves_iff p m).mpr h.1
        exact (List.find?_eq_none.mp found m mem (decide_eq_true h.2)).elim
    | some reply =>
      have inside := List.find?_some found
      exact ⟨(mem_legalMoves_iff _ _).mp (List.mem_of_find?_eq_some found),
        of_decide_eq_true inside⟩
  · rw [if_neg side] at h
    rw [if_neg side, if_neg side]
    exact ⟨rfl, h.2⟩

def prune (c : Color) (t : Table) : Table :=
  t.filter fun e => decide (ValidAt c t e.position (pick c t e.position))

theorem prune_subset (c : Color) (t : Table) : Within (prune c t) t := by
  rintro p ⟨e, he, eq⟩
  exact ⟨e, (List.mem_filter.mp he).1, eq⟩

theorem prune_preserves {c : Color} {a t : Table} (valid : Valid c a) (sub : Within a t) :
    Within a (prune c t) := by
  intro p hp
  obtain ⟨e, he, eq⟩ := sub p hp
  have h := ((valid.at_lookup hp).transfer eq.symm).enlarge sub
  exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true (pick_valid h)⟩, eq⟩

def stabilize (c : Color) (t : Table) : Table :=
  let smaller := prune c t
  if smaller.length < t.length then stabilize c smaller else t
termination_by t.length

/-- The search ignores input prescriptions. Only the candidate positions matter. -/
def search (c : Color) (seed : Table) : Table :=
  let t := stabilize c seed
  t.map fun e => ⟨e.position, pick c t e.position⟩

private theorem stabilize_spec (c : Color) (t : Table) :
    let result := stabilize c t
    Within result t ∧ prune c result = result ∧
      ∀ a, Valid c a → Within a t → Within a result := by
  rw [stabilize]
  dsimp only
  split
  · obtain ⟨sub, stable, greatest⟩ := stabilize_spec c (prune c t)
    exact ⟨sub.trans (prune_subset c t), stable,
      fun a valid h => greatest a valid (prune_preserves valid h)⟩
  · rename_i h
    have eq : (prune c t).length = t.length :=
      Nat.le_antisymm (List.length_filter_le _ _) (Nat.le_of_not_lt h)
    exact ⟨fun _ hp => hp, List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp eq),
      fun _ _ sub => sub⟩
termination_by t.length

private theorem search_keys (c : Color) (t : Table) (p : Position) :
    Covers (search c t) p ↔ Covers (stabilize c t) p := by
  simp only [Covers, search, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, eq⟩
    exact ⟨e, he, eq⟩
  · rintro ⟨e, he, eq⟩
    exact ⟨_, ⟨e, he, rfl⟩, eq⟩

theorem search_valid (c : Color) (t : Table) : Valid c (search c t) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have stable := (stabilize_spec c t).2.1
  have h := List.filter_eq_self.mp stable r hr
  exact (of_decide_eq_true h : ValidAt c (stabilize c t) r.position _).enlarge
    (fun p => (search_keys c t p).mpr)

/-- The returned region is the greatest one certifiable within this seed.
    This is relative to the candidate set and the checker's exit rule. -/
theorem search_greatest (c : Color) (t : Table) :
    Within (search c t) t ∧ ∀ a, Valid c a → Within a t → Within a (search c t) := by
  obtain ⟨sub, _, greatest⟩ := stabilize_spec c t
  exact ⟨fun p hp => sub p ((search_keys c t p).mp hp),
    fun a valid h p hp => (search_keys c t p).mpr (greatest a valid h p hp)⟩

end SolveChess.Defense
