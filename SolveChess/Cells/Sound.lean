import SolveChess.Cells

/-! # An accepted certificate gives a defense

Each part of the checker is matched with the legal moves it stands for.
The final theorem has the form every other bound in the project has. -/

namespace SolveChess.Cells

open Bounds Frozen Replay Fast

variable {p : Position} {S : Board} {K : Kings} {a c : Color} {ep : Option Square}

theorem noKingB_iff : noKingB S = true ↔ NoKing S := by
  simp only [noKingB, List.all_eq_true, NoKing]
  constructor
  · intro h s q hs
    have := h s (mem_men.mpr (by simp [hs]))
    simpa [hs] using this
  · intro h s _
    cases hs : S s with
    | none => rfl
    | some q => simpa using h s q hs

theorem gone_iff : gone S a = true ↔ ∀ s q, S s = some q → q.color ≠ a := by
  simp only [gone, List.all_eq_true]
  constructor
  · intro h s q hs
    have := h s (mem_men.mpr (by simp [hs]))
    simpa [hs] using this
  · intro h s _
    cases hs : S s with
    | none => rfl
    | some q => simpa using h s q hs

theorem king_unique (nk : NoKing S) (fit : Fits S K) {s : Square}
    (h : place S K s = some ⟨c, .king⟩) : s = K c := by
  rcases place_cases (S := S) fit.apart s with ⟨d, e, v⟩ | ⟨-, v⟩
  · rw [v] at h; cases h; exact e.symm
  · rw [v] at h; exact (nk _ _ h rfl).elim

theorem kingAt_place (nk : NoKing S) (fit : Fits S K) (c : Color) :
    kingAt (place S K) c = some (K c) := by
  unfold kingAt
  cases found : Square.all.find? fun s => decide (place S K s = some ⟨c, .king⟩) with
  | none =>
    have := List.find?_eq_none.mp found (K c) (Square.mem_all _)
    simp [place_king fit.apart c] at this
  | some s =>
    have := List.find?_some found
    rw [king_unique nk fit (of_decide_eq_true this)]

theorem kingAt_some {B : Board} {s : Square} (h : kingAt B c = some s) :
    B s = some ⟨c, .king⟩ := by
  have := List.find?_some (p := fun s => decide (B s = some ⟨c, .king⟩)) h
  exact of_decide_eq_true this

theorem strip_place (fit : Fits S K) : strip (place S K) K = S := by
  apply Board.ext
  intro x
  have w := fit.empty .white
  have b := fit.empty .black
  simp only [strip, place, Board.set]
  grind

/-- Positions with a held pair are covered. -/
theorem covers_of_shows {t : Certificate} (h : Shows p S K c)
    (hit : mem (held t a S c (effectiveEnPassant p)) K = true) : covers a t p = true := by
  have main : ∀ K' : Kings, K' = K → (noKingB (strip p.board K') &&
      decide (effectiveCastling p = .none) &&
      mem (held t a (strip p.board K') p.sideToMove (effectiveEnPassant p)) K') = true := by
    rintro _ rfl
    simp only [h.board, strip_place h.fit, h.turn, h.rights, hit, noKingB_iff.mpr h.clean,
      decide_true, Bool.and_self]
  unfold covers
  have w := kingAt_place h.clean h.fit .white
  have b := kingAt_place h.clean h.fit .black
  rw [← h.board] at w b
  rw [w, b]
  exact main _ (by funext x; cases x <;> rfl)

theorem shows_of_covers {t : Certificate} (h : covers a t p = true) :
    ∃ S K, Shows p S K p.sideToMove ∧
      mem (held t a S p.sideToMove (effectiveEnPassant p)) K = true := by
  unfold covers at h
  split at h
  · rename_i w b hw hb
    have hw := kingAt_some hw
    have hb := kingAt_some hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨nk, rights⟩, hit⟩ := h
    have ne : w ≠ b := by rintro rfl; rw [hw] at hb; cases hb
    refine ⟨_, _, ⟨?_, rfl, rights, noKingB_iff.mp nk, ⟨?_, ne⟩⟩, hit⟩
    · apply Board.ext
      intro x
      simp only [strip, place, Board.set]
      grind
    · intro d
      cases d <;> simp [strip, Board.set, ne]
  · cases h

/-! ## Background moves -/

theorem tries_cover (nk : NoKing S) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (ps : IsPseudoLegalMove (bare S c ep) m) : m ∈ tries q m.fromSq := by
  by_cases pawn : q.kind = .pawn
  · have := mem_pawnCandidates ps hq pawn
    simpa [tries, pawn] using this
  · have col : q.color = c := by have := ps.2.2; simp only [bare, hq] at this; exact this.1
    have := (pseudo_iff_attacks (pos := bare S c ep) hq col (nk _ _ hq) pawn).mp ps
    have aim := aims_cover ((attacks_iff _ _ _ _).mp this.2.2).1
    have : m ∈ (aims q m.fromSq).map fun t => (⟨m.fromSq, t, none⟩ : Move) :=
      List.mem_map.mpr ⟨_, aim, by cases m; simp_all⟩
    cases hk : q.kind <;> simp_all [tries]

theorem mem_moves (nk : NoKing S) {k : PieceKind} {m : Move} :
    (k, m) ∈ moves S c ep ↔ ∃ q, S m.fromSq = some q ∧ q.kind = k ∧
      IsPseudoLegalMove (bare S c ep) m := by
  simp only [moves, List.mem_flatMap]
  constructor
  · rintro ⟨s, -, h⟩
    cases hs : S s with
    | none => simp [hs] at h
    | some q =>
      by_cases col : q.color = c
      · simp only [hs, col, beq_self_eq_true, cond_true, List.mem_map, List.mem_filter,
          decide_eq_true_eq, Prod.mk.injEq] at h
        obtain ⟨m', ⟨tried, ps⟩, rfl, rfl⟩ := h
        have src : m'.fromSq = s := by
          unfold tries at tried
          split at tried
          · exact fromSq_of_mem_pawnCandidates tried
          · obtain ⟨t, -, rfl⟩ := List.mem_map.mp tried; rfl
        exact ⟨q, by rw [src]; exact hs, rfl, ps⟩
      · have : (q.color == c) = false := by simp [col]
        simp [hs, this] at h
  · rintro ⟨q, hq, rfl, ps⟩
    have col : q.color = c := by have := ps.2.2; simp only [bare, hq] at this; exact this.1
    refine ⟨m.fromSq, mem_men.mpr (by simp [hq]), ?_⟩
    simp only [hq, col, beq_self_eq_true, cond_true, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨m, ⟨tries_cover nk hq ps, ps⟩, rfl⟩

theorem mem_barred {k : PieceKind} {m : Move} : mem (barred S c k m) K = false ↔
    (∀ d, K d ∉ lane k m) ∧ mem (checked (after S m) c (men (after S m))) K = false := by
  simp only [barred, mem_or, Bool.or_eq_false_iff, mem_touching]

theorem mem_foldr {α : Type} (f : α → Nat) (keep : α → Bool) (l : List α) :
    mem (l.foldr (fun x X => bif keep x then f x ||| X else X) 0) K = true ↔
      ∃ x ∈ l, keep x = true ∧ mem (f x) K = true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    cases hx : keep x
    · simp only [cond_false, ih]; simp
    · simp only [cond_true, mem_or, Bool.or_eq_true, ih]; simp

/-- En passant, decided for all pairs at once. -/
theorem mem_passing (h : Shows p S K c) :
    mem (passing S c p.enPassant) K = true ↔ HasLegalEnPassant p := by
  have same : enPassantCandidates (bare S c p.enPassant) = enPassantCandidates p := by
    simp only [enPassantCandidates, bare, h.turn]
  unfold passing
  rw [mem_foldr (fun m => diff full (barred S c .pawn m))
      (fun m => decide (IsPseudoLegalMove (bare S c p.enPassant) m) &&
        decide (IsEnPassantMove (bare S c p.enPassant) m)), same,
    hasLegalEnPassant_iff_exists_mem]
  simp only [Bool.and_eq_true, decide_eq_true_eq, mem_diff, mem_full, true_and, Bool.not_eq_true']
  constructor
  · rintro ⟨m, hm, ⟨ps, e⟩, free⟩
    obtain ⟨off, safe⟩ := mem_barred.mp free
    have hq : S m.fromSq = some ⟨c, .pawn⟩ := e.1
    have ep_p : IsEnPassantMove p m :=
      (ep_place h (fun d x => off d (by simp [lane, x])) (fun d => h.fit.off (by simp [hq]) d)
        Iff.rfl).mpr e
    exact ⟨m, hm, (legal_iff h hq (fun _ x => x.2.2.2.2.1) id).mpr ⟨ps, off, safe⟩, ep_p⟩
  · rintro ⟨m, hm, leg, e⟩
    have at_p := e.1
    rw [h.board, h.turn] at at_p
    have hq : S m.fromSq = some ⟨c, .pawn⟩ := by
      rcases place_cases (S := S) h.fit.apart m.fromSq with ⟨d, -, v⟩ | ⟨-, v⟩
      · rw [v] at at_p; cases at_p
      · rw [v] at at_p; exact at_p
    obtain ⟨ps, off, safe⟩ := (legal_iff h hq (fun _ x => x.2.2.2.2.1) id).mp leg
    exact ⟨m, hm, ⟨ps, (ep_place h (fun d x => off d (by simp [lane, x]))
      (fun d => h.fit.off (by simp [hq]) d) Iff.rfl).mp e⟩, mem_barred.mpr ⟨off, safe⟩⟩

/-- The cell a background move arrives in, with the right target. -/
theorem mem_arrive (h : Shows p S K c) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (after_ : Shows (applyMove p m) (after S m) K c.opponent)
    (look : Board → Option Square → Nat) :
    mem (arrive look S c m) K =
      mem (look (after S m) (effectiveEnPassant (applyMove p m))) K := by
  have raw : (applyMove p m).enPassant = jumped S m := by
    simp only [applyMove, jumped, bare, h.board]
    rw [place_off (fun d => h.fit.off (by simp [hq]) d)]
  have legal := mem_passing after_
  rw [raw] at legal
  unfold arrive effectiveEnPassant
  rw [raw]
  cases to : jumped S m with
  | none => simp
  | some e =>
    rw [to] at legal
    simp only [mem_or, mem_and, mem_diff]
    by_cases can : HasLegalEnPassant (applyMove p m)
    · rw [legal.mpr can, if_pos can]; simp
    · have : mem (passing (after S m) c.opponent (some e)) K = false :=
        Bool.eq_false_iff.mpr fun x => can (legal.mp x)
      rw [this, if_neg can]; simp

/-! ## Every legal move, by kind -/

/-- Where a legal move leads. -/
def Lands (look : Board → Option Square → Nat) (p : Position) (c : Color) (m : Move) : Prop :=
  ∃ S' K', Shows (applyMove p m) S' K' c.opponent ∧
    mem (look S' (effectiveEnPassant (applyMove p m))) K' = true

theorem mover (h : Shows p S K c) {m : Move} (leg : IsLegalMove p m) :
    m.fromSq = K c ∨ ∃ q, S m.fromSq = some q := by
  have from_ := leg.1.2.2
  rw [h.board, h.turn] at from_
  rcases place_cases (S := S) h.fit.apart m.fromSq with ⟨d, e, v⟩ | ⟨-, v⟩
  · rw [v] at from_
    have : d = c := from_.1
    exact .inl (by rw [← e, this])
  · rw [v] at from_
    cases hs : S m.fromSq with
    | none => simp [hs] at from_
    | some q => exact .inr ⟨q, rfl⟩

theorem king_target (h : Shows p S K c) (t : Square) :
    effectiveEnPassant (applyMove p ⟨K c, t, none⟩) = none := by
  have : (applyMove p ⟨K c, t, none⟩).enPassant = none := by
    simp [applyMove, h.board, place_king h.fit.apart c]
  simp [effectiveEnPassant, this]

theorem set_self {S : Board} {s : Square} (h : S s = none) : S.set s none = S := by
  apply Board.ext
  intro x
  by_cases e : x = s
  · subst e; rw [Board.set_same, h]
  · rw [Board.set_ne _ _ e]

theorem Shows.legal_iff (h : Shows p S K c) (target : effectiveEnPassant p = ep) {m : Move}
    {q : Piece} (hq : S m.fromSq = some q) :
    IsLegalMove p m ↔ IsPseudoLegalMove (bare S c ep) m ∧ mem (barred S c q.kind m) K = false := by
  rw [Cells.legal_iff h hq, mem_barred]
  · intro leg e
    have : HasLegalEnPassant p := ⟨m, leg, e⟩
    rw [← target, effectiveEnPassant, if_pos this]
    exact e.2.2.2.2.1
  · intro e
    rw [← target, effectiveEnPassant] at e
    split at e
    · exact e
    · cases e

theorem mem_grabs (look : Board → Option Square → Nat) :
    mem (grabs look S c) K = true ↔ ∃ q, S (K c) = some q ∧ q.color = c.opponent ∧
      mem (look (S.set (K c) none) none) K = true ∧
      mem (checked (S.set (K c) none) c (men (S.set (K c) none))) K = false := by
  have : ∀ l : List Square, mem (l.foldr (fun s X => match S s with
      | some q => bif q.color == c.opponent then
          (at_ c s &&& diff (look (S.set s none) none)
            (checked (S.set s none) c (men (S.set s none)))) ||| X else X
      | none => X) 0) K = true ↔ K c ∈ l ∧ ∃ q, S (K c) = some q ∧ q.color = c.opponent ∧
        mem (look (S.set (K c) none) none) K = true ∧
        mem (checked (S.set (K c) none) c (men (S.set (K c) none))) K = false := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.foldr_cons, List.mem_cons]
      cases hs : S s with
      | none =>
        simp only [ih]
        constructor
        · rintro ⟨x, y⟩; exact ⟨.inr x, y⟩
        · rintro ⟨rfl | x, y⟩
          · obtain ⟨q, z, -⟩ := y; rw [hs] at z; cases z
          · exact ⟨x, y⟩
      | some q =>
        by_cases col : q.color = c.opponent
        · simp only [col, beq_self_eq_true, cond_true, mem_or, mem_and, mem_at, mem_diff,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ih]
          constructor
          · rintro (⟨rfl, x, y⟩ | ⟨x, y⟩)
            · exact ⟨.inl rfl, q, hs, col, x, y⟩
            · exact ⟨.inr x, y⟩
          · rintro ⟨rfl | x, y⟩
            · obtain ⟨-, -, -, y, z⟩ := y; exact .inl ⟨rfl, y, z⟩
            · exact .inr ⟨x, y⟩
        · have no : (q.color == c.opponent) = false := by simp [col]
          simp only [no, cond_false, ih]
          constructor
          · rintro ⟨x, y⟩; exact ⟨.inr x, y⟩
          · rintro ⟨rfl | x, y⟩
            · obtain ⟨r, z, w, -⟩ := y; rw [hs] at z; cases z; exact (col w).elim
            · exact ⟨x, y⟩
  refine Iff.trans (this (men S)) ?_
  constructor
  · exact fun h => h.2
  · rintro ⟨q, h⟩; exact ⟨mem_men.mpr (by simp [h.1]), q, h⟩

/-- **A reached pair has a legal move into a held cell.** -/
theorem reach_sound (h : Shows p S K c) (target : effectiveEnPassant p = ep)
    (look : Board → Option Square → Nat) (hit : mem (reach look S c ep) K = true) :
    ∃ m, IsLegalMove p m ∧ Lands look p c m := by
  rw [reach, mem_or, Bool.or_eq_true, mem_around] at hit
  rcases hit with ⟨s, near, hs⟩ | hit
  · rw [mem_or, Bool.or_eq_true, mem_grabs] at hs
    simp only [Kings.move_same, mem_diff, mem_or, mem_on, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not, mem_men] at hs
    have land (ok : targetOK S c s = true)
        (safe : mem (checked (S.set s none) c (men (S.set s none))) (K.move c s) = false)
        (look_ : mem (look (S.set s none) none) (K.move c s) = true) :
        ∃ m, IsLegalMove p m ∧ Lands look p c m := by
      have off : K c.opponent ≠ s := by
        have := checked_apart safe
        rw [Kings.move_same, Kings.move_other] at this
        exact this.symm
      exact ⟨⟨K c, s, none⟩, (king_iff h rfl).mpr ⟨rfl, near.symm, ok, off, safe⟩, _, _,
        h.step near.symm ok off, by rw [king_target h]; exact look_⟩
    rcases hs with ⟨look_, empty, safe⟩ | ⟨q, hq, col, look_, safe⟩
    · have empty : S s = none := Classical.byContradiction empty
      refine land (by simp [targetOK, empty]) ?_ ?_ <;> rw [set_self empty] <;> assumption
    · exact land (by simp [targetOK, hq, col, h.clean _ _ hq]) safe look_
  · have := (mem_foldr (fun km : PieceKind × Move =>
      diff (arrive look S c km.2) (barred S c km.1 km.2)) (fun _ => true) _).mp hit
    obtain ⟨⟨k, m⟩, hm, -, hit⟩ := this
    simp only [mem_diff, Bool.and_eq_true, Bool.not_eq_true'] at hit
    obtain ⟨q, hq, rfl, ps⟩ := (mem_moves h.clean).mp hm
    have shows_ := h.piece hq (mem_barred.mp hit.2).1 ps
    exact ⟨m, (h.legal_iff target hq).mpr ⟨ps, hit.2⟩, _, _, shows_, by
      rw [← mem_arrive h hq shows_]; exact hit.1⟩

/-- A pair that reaches nothing at all has no legal move. -/
theorem reach_full (h : Shows p S K c) (target : effectiveEnPassant p = ep)
    (legal : HasLegalMove p) : mem (reach (fun _ _ => full) S c ep) K = true := by
  obtain ⟨m, leg⟩ := legal
  rw [reach, mem_or, Bool.or_eq_true]
  by_cases king : m.fromSq = K c
  · left
    obtain ⟨-, near, ok, off, safe⟩ := (king_iff h king).mp leg
    refine (mem_around ..).mpr ⟨m.toSq, near.symm, ?_⟩
    rw [mem_or, Bool.or_eq_true, mem_grabs]
    simp only [Kings.move_same, mem_diff, mem_or, mem_on, mem_full, Bool.true_and,
      Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, mem_men, true_and]
    cases hs : S m.toSq with
    | none => left; rw [set_self hs] at safe; exact ⟨by simp, safe⟩
    | some q =>
      right
      have := targetOK_iff.mp ok
      rw [hs] at this
      exact ⟨q, rfl, this.1, safe⟩
  · right
    obtain ⟨q, hq⟩ := (mover h leg).resolve_left king
    obtain ⟨ps, free⟩ := (h.legal_iff target hq).mp leg
    refine (mem_foldr (fun km : PieceKind × Move =>
      diff (arrive (fun _ _ => full) S c km.2) (barred S c km.1 km.2)) (fun _ => true) _).mpr
      ⟨(q.kind, m), (mem_moves h.clean).mpr ⟨q, hq, rfl, ps⟩, rfl, ?_⟩
    rw [mem_diff, free, mem_arrive h hq (h.piece hq (mem_barred.mp free).1 ps), mem_full]
    rfl

/-- **Every attacking move stays inside.** -/
theorem survives_sound {t : Certificate} (h : Shows p S K a) (target : effectiveEnPassant p = ep)
    {X : Nat} (ok : survives t a S ep X = true) (inside : mem X K = true) (m : Move)
    (leg : IsLegalMove p m) : Lands (fun B e => held t a B a.opponent e) p a m := by
  simp only [survives, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨quiet, takes⟩, others⟩ := ok
  by_cases king : m.fromSq = K a
  · obtain ⟨prom, near, ok, off, safe⟩ := (king_iff h king).mp leg
    have eq : m = ⟨K a, m.toSq, none⟩ := by cases m; simp_all
    have from_ : mem (around a X) (K.move a m.toSq) = true :=
      (mem_around ..).mpr ⟨K a, by rw [Kings.move_same]; exact near, by simpa using inside⟩
    refine ⟨S.set m.toSq none, K.move a m.toSq, by rw [eq]; exact h.step near ok off, ?_⟩
    rw [eq, king_target h]
    cases hs : S m.toSq with
    | none =>
      rw [set_self hs] at safe ⊢
      refine sub_mem quiet ?_
      simp only [mem_diff, from_, mem_or, mem_on, Kings.move_same, mem_men, hs, safe]
      simp
    | some q =>
      have col := targetOK_iff.mp ok
      rw [hs] at col
      have one := takes m.toSq (mem_men.mpr (by simp [hs]))
      have ne : (q.color == a) = false := by rw [col.1]; cases a <;> rfl
      simp only [hs, ne, Bool.false_or] at one
      refine sub_mem one ?_
      simp only [mem_diff, mem_and, from_, mem_at, Kings.move_same, safe]
      simp
  · obtain ⟨q, hq⟩ := (mover h leg).resolve_left king
    obtain ⟨ps, free⟩ := (h.legal_iff target hq).mp leg
    have shows_ := h.piece hq (mem_barred.mp free).1 ps
    refine ⟨_, _, shows_, ?_⟩
    refine (mem_arrive h hq shows_ (fun B e => held t a B a.opponent e)).symm.trans ?_
    refine sub_mem (others (q.kind, m) ((mem_moves h.clean).mpr ⟨q, hq, rfl, ps⟩)) ?_
    rw [mem_diff, inside, free]; rfl

/-! ## The certificate as a whole -/

/-- Finding a cell brings back the test it passed. -/
theorem passed {t : Certificate} (ok : check a t = true) (alive : gone S a = false)
    (hit : mem (held t a S c ep) K = true) : ∃ X, mem X K = true ∧
      if c = a then survives t a S ep X = true else answers t a S ep X = true := by
  simp only [held, alive, cond_false] at hit
  cases found : t.find (key S c ep) with
  | none => simp [found] at hit
  | some X =>
    rw [found] at hit
    refine ⟨X, hit, ?_⟩
    have pass := Tree.all_spec ok _ (Tree.find_mem found)
    simp only [cellOK, Bool.and_eq_true, Board.pack_eq] at pass
    obtain ⟨⟨same, -⟩, pass⟩ := pass
    have same := keyCode_inj (Nat.eq_of_beq_eq_true same)
    simp only [PositionKey.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2.2] at pass
    split <;> rename_i e <;> simpa [e] using pass

theorem only_king (h : Shows p S K c) (g : gone S a = true) : OnlyKing a p.board := by
  intro s q hs col
  rw [h.board] at hs
  rcases place_cases (S := S) h.fit.apart s with ⟨d, -, v⟩ | ⟨-, v⟩
  · rw [v] at hs; cases hs; rfl
  · rw [v] at hs; exact (gone_iff.mp g s q hs col).elim

/-- No held position with the defender to move is checkmate. -/
theorem not_mate {t : Certificate} (ok : check a t = true) (h : Shows p S K a.opponent)
    (hit : mem (held t a S a.opponent (effectiveEnPassant p)) K = true)
    (safe : ¬ InCheck p.board a) : ¬ Mate a p := by
  intro mate
  have chk : InCheck p.board a.opponent := by have := mate.1.1; rwa [h.turn] at this
  cases g : gone S a with
  | true => exact (only_king h g).no_check safe chk
  | false =>
    obtain ⟨X, inside, pass⟩ := passed ok g hit
    have ne : a.opponent ≠ a := by cases a <;> decide
    rw [if_neg ne] at pass
    simp only [answers, Bool.or_eq_true, Bool.and_eq_true] at pass
    by_cases r : mem (reach (fun B e => held t a B a e) S a.opponent (effectiveEnPassant p)) K = true
    · obtain ⟨m, leg, -⟩ := reach_sound h rfl _ r
      exact mate.1.2 ⟨m, leg⟩
    · have left : mem (diff X (reach (fun B e => held t a B a e) S a.opponent
          (effectiveEnPassant p))) K = true := by simp [inside, r]
      rcases pass with zero | ⟨-, calm⟩
      · rw [Nat.eq_of_beq_eq_true zero, mem_zero] at left; cases left
      · have calm := congrArg (mem · K) (Nat.eq_of_beq_eq_true calm)
        simp only [mem_and, left, mem_zero, Bool.true_and] at calm
        rw [h.board] at chk
        rw [(mem_checked h.clean h.fit _).mpr chk] at calm
        cases calm

/-- **Soundness.** An accepted certificate gives a valid upper bound at
    every position, beside a rule that already covers a lone king. -/
theorem sound {rule : Upper} (rule_ok : ∀ p, UpperOK noKeys a rule p)
    (exit : ∀ p, OnlyKing a p.board → rule p = 0) {t : Certificate} (ok : check a t = true)
    (p : Position) : UpperOK noKeys a (bound a rule t) p := by
  have le (q : Position) : bound a rule t q ≤ rule q := by
    unfold bound; cases covers a t q <;> simp
  by_cases low : bound a rule t p = rule p
  · exact upperOK_mono low le (rule_ok p)
  have cov : covers a t p = true := by
    cases h : covers a t p with
    | true => rfl
    | false => exact (low (by simp [bound, h])).elim
  have zero : bound a rule t p = 0 := by simp [bound, cov]
  obtain ⟨S, K, h, hit⟩ := shows_of_covers cov
  have alive : gone S a = false := by
    cases g : gone S a with
    | false => rfl
    | true => exact (low (by rw [zero, exit p (only_king h g)])).elim
  -- Landing in a held cell stops the attack.
  have stops {m : Move} (leg : IsLegalMove p m)
      (land : Lands (fun B e => held t a B p.sideToMove.opponent e) p p.sideToMove m) :
      Stops noKeys a (bound a rule t) p m := by
    obtain ⟨S', K', h', hit'⟩ := land
    have next : bound a rule t (applyMove p m) = 0 := by
      simp [bound, covers_of_shows h' hit']
    refine ⟨.inr ?_, ?_⟩
    · split
      · exact next
      · exact .inr (by rw [next]; exact Nat.zero_le _)
    · by_cases turn : p.sideToMove = a
      · rw [turn] at h' hit'
        exact not_mate ok h' hit' (turn ▸ leg.2)
      · intro mate
        have : p.sideToMove = a := by
          have := mate.2
          simpa [applyMove] using this
        exact turn this
  obtain ⟨X, inside, pass⟩ := passed ok alive hit
  by_cases legal : HasLegalMove p
  · refine .inr (.inr (.inr (.inr ?_)))
    by_cases turn : p.sideToMove = a
    · rw [if_pos turn]
      rw [if_pos turn] at pass
      intro m leg
      refine stops leg ?_
      rw [turn] at h ⊢
      exact survives_sound h rfl pass inside m leg
    · rw [if_neg turn]
      rw [if_neg turn] at pass
      have opp : p.sideToMove = a.opponent := by
        cases e : p.sideToMove <;> cases a <;> simp_all [Color.opponent]
      rw [opp] at h
      simp only [answers, Bool.or_eq_true, Bool.and_eq_true] at pass
      have r : mem (reach (fun B e => held t a B a e) S a.opponent (effectiveEnPassant p)) K
          = true := by
        apply Classical.byContradiction
        intro r
        have left : mem (diff X (reach (fun B e => held t a B a e) S a.opponent
            (effectiveEnPassant p))) K = true := by
          rw [mem_diff, inside, Bool.eq_false_iff.mpr r]; rfl
        rcases pass with nil | ⟨stuck, -⟩
        · rw [Nat.eq_of_beq_eq_true nil, mem_zero] at left; cases left
        · have := sub_mem stuck left
          simp [reach_full h rfl legal] at this
      obtain ⟨m, leg, land⟩ := reach_sound h rfl _ r
      refine ⟨m, leg, stops leg ?_⟩
      rw [opp]
      simpa using land
  · exact .inr (.inr (.inl legal))

/-- The start needs its own test. A certificate that leaves it out can
    still pass every local test. -/
def checkStart (a : Color) (rule : Upper) (t : Certificate) (p : Position) (clock : Nat) : Bool :=
  decide (bound a rule t p ≤ clock) && !mateB a p

/-- The player a certificate gives, from any clock and history. -/
theorem defends {t : Certificate} (ok : check a t = true) {s : GameState}
    (start : checkStart a (loneKing a) t s.position s.halfMoveClock = true) :
    ForcesAtLeastDraw a.opponent
      (defend noKeys a (bound a (loneKing a) t) (claimLimit s)) s := by
  simp only [checkStart, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at start
  exact defend_safe (sound (loneKing_ok _ a) (fun _ h => loneKing_eq_zero h) ok)
    (fun _ h => by simp [noKeys] at h) start.1
    (fun mate => by simp [mateB_iff.mpr mate] at start)

/-- info: 'SolveChess.Cells.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sound

/-- info: 'SolveChess.Cells.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound

end SolveChess.Cells
