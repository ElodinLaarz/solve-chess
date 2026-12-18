import SolveChess.DefenseSearch

/-! # A certified defense against a white a-pawn

Black keeps its king on a7, a8 or b8 while the pawn remains on the board.
The table has a row per placement and turn. Its proof factors through
square geometry so the kernel need not scan the table for every reply.
-/

namespace SolveChess.Corner

open Square Defense

def corner : List Square := [a7, a8, b8]
def fileA : List Square := [a2, a3, a4, a5, a6, a7]

/-- The closed neighborhood of a king, including its own square. -/
def Near (x y : Square) : Prop :=
  (x.fileDiff y).natAbs ≤ 1 ∧ (x.rankDiff y).natAbs ≤ 1

instance (x y : Square) : Decidable (Near x y) := by unfold Near; infer_instance

def Threat (a x : Square) : Prop :=
  (a.fileDiff x).natAbs = 1 ∧ a.rankDiff x = 1

instance (a x : Square) : Decidable (Threat a x) := by unfold Threat; infer_instance

/-- White king, black king, white pawn and player to move. A pawn checking
    the black king is possible only on Black's turn. -/
def Admissible (w k a : Square) (turn : Color) : Prop :=
  k ∈ corner ∧ a ∈ fileA ∧ w ≠ a ∧ k ≠ a ∧ ¬ Near w k ∧
  (turn = .white → ¬ Threat a k)

instance (w k a : Square) (turn : Color) : Decidable (Admissible w k a turn) := by
  unfold Admissible
  infer_instance

/-- Placing the black king on the pawn square also represents the board
    immediately after a capture. Kings take precedence in this definition. -/
def board (w k a : Square) : Board := Board.mk fun s =>
  if s = w then some ⟨.white, .king⟩
  else if s = k then some ⟨.black, .king⟩
  else if s = a then some ⟨.white, .pawn⟩
  else none

def position (w k a : Square) (turn : Color) : Position :=
  ⟨board w k a, turn, .none, none⟩

/-- The family is specified by pieces and turn. Castling and en passant
    fields cannot affect play with this material. -/
def Inside (p : Position) : Prop :=
  ∃ w k a, p.board = board w k a ∧ Admissible w k a p.sideToMove

def Safe (w a t : Square) : Prop := ¬ Near w t ∧ ¬ Threat a t
instance (w a t : Square) : Decidable (Safe w a t) := by unfold Safe; infer_instance

def prescription (w k a : Square) : Option Move :=
  if k ≠ a8 then some ⟨k, a8, none⟩
  else if Safe w a b8 then some ⟨k, b8, none⟩
  else if Safe w a a7 then some ⟨k, a7, none⟩
  else none

def row (w k a : Square) (turn : Color) : Entry :=
  ⟨position w k a turn, if turn = .black then prescription w k a else none⟩

def table : Table :=
  fileA.flatMap fun a =>
  corner.flatMap fun k =>
  Square.all.flatMap fun w =>
  [Color.white, .black].filterMap fun turn =>
    if Admissible w k a turn then some (row w k a turn) else none

theorem table_size : table.length = 1910 := by decide +kernel

theorem mem_table {e : Entry} : e ∈ table ↔
    ∃ w k a turn, Admissible w k a turn ∧ e = row w k a turn := by
  simp only [table, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, k, _, w, _, turn, _, h⟩
    split at h
    · exact ⟨w, k, a, turn, ‹_›, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨w, k, a, turn, h, rfl⟩
    exact ⟨a, h.2.1, k, h.1, w, Square.mem_all _, turn,
      by cases turn <;> simp, if_pos h⟩

private theorem occupant {w k a x : Square} {p : Piece} (h : board w k a x = some p) :
    (x = w ∧ p = ⟨.white, .king⟩) ∨ (x = k ∧ p = ⟨.black, .king⟩) ∨
    (x = a ∧ p = ⟨.white, .pawn⟩) := by
  simp only [board] at h
  split at h
  · exact .inl ⟨‹_›, (Option.some.inj h).symm⟩
  split at h
  · exact .inr (.inl ⟨‹_›, (Option.some.inj h).symm⟩)
  split at h
  · exact .inr (.inr ⟨‹_›, (Option.some.inj h).symm⟩)
  contradiction

private theorem noEP {w k a : Square} {p : Position} (hb : p.board = board w k a) :
    ¬ HasLegalEnPassant p := by
  rintro ⟨m, _, h⟩
  rcases h with ⟨h₁, _, _, _, _, h₂, _⟩
  rw [hb] at h₁ h₂
  cases side : p.sideToMove with
  | white =>
    rw [side] at h₂
    rcases occupant h₂ with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> contradiction
  | black =>
    rw [side] at h₁
    rcases occupant h₁ with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> contradiction

private theorem key_eq {w k a : Square} {p : Position} (hb : p.board = board w k a) :
    positionKey (position w k a p.sideToMove) = positionKey p := by
  have noRook (s : Square) (c : Color) : board w k a s ≠ some ⟨c, .rook⟩ := by
    intro h
    rcases occupant h with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> simp at he
  simp [positionKey, effectiveEnPassant, noEP hb, position, effectiveCastling, hb,
    CastlingRights.none, noRook]

theorem covers {p : Position} (hp : Inside p) : Covers table p := by
  obtain ⟨w, k, a, hb, h⟩ := hp
  exact ⟨row w k a p.sideToMove, mem_table.mpr ⟨w, k, a, _, h, rfl⟩, key_eq hb⟩

private theorem Near.symm {x y : Square} (h : Near x y) : Near y x := by
  have swap (a b : Int) : (a - b).natAbs = (b - a).natAbs := by
    rw [← Int.natAbs_neg, Int.neg_sub]
  simpa only [Near, fileDiff, rankDiff, swap] using h

private theorem separated {x y : Square} (h : ¬ Near x y) : x ≠ y := by
  rintro rfl
  exact h (by simp [Near, fileDiff, rankDiff])

private theorem white_check {w k a : Square} (wk : w ≠ k) :
    InCheck (board w k a) .white ↔ Near w k := by
  constructor
  · rintro ⟨x, hx, y, hy⟩
    rcases occupant hx with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> try contradiction
    cases he : board x k a y with
    | none => simp [he] at hy
    | some pc =>
      rw [he] at hy
      obtain ⟨hc, ha⟩ := hy
      rcases occupant he with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> try contradiction
      exact Near.symm ha.2
  · intro h
    refine ⟨w, by simp [board], k, ?_⟩
    rw [show board w k a k = some ⟨.black, .king⟩ by simp [board, wk.symm]]
    exact ⟨rfl, wk.symm, h.symm⟩

private theorem black_check {w k a : Square} (wk : w ≠ k) (wa : w ≠ a) :
    InCheck (board w k a) .black ↔ Near w k ∨ Threat a k := by
  constructor
  · rintro ⟨x, hx, y, hy⟩
    rcases occupant hx with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ <;> try contradiction
    cases he : board w x a y with
    | none => simp [he] at hy
    | some pc =>
      rw [he] at hy
      obtain ⟨hc, ha⟩ := hy
      rcases occupant he with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ha.2
      · contradiction
      · exact .inr ha.2
  · intro h
    refine ⟨k, by simp [board, wk.symm], ?_⟩
    rcases h with near | threat
    · refine ⟨w, ?_⟩
      rw [show board w k a w = some ⟨.white, .king⟩ by simp [board]]
      exact ⟨rfl, wk, near⟩
    · have ak : a ≠ k := by
        rintro rfl
        simp [Threat, fileDiff] at threat
      refine ⟨a, ?_⟩
      rw [show board w k a a = some ⟨.white, .pawn⟩ by simp [board, wa.symm, ak]]
      exact ⟨rfl, ak, threat⟩

/-- On distinct squares, the geometry test excludes exactly the placements
    where the side that just moved would be in check. -/
theorem admissible_iff {w k a : Square} {turn : Color} :
    Admissible w k a turn ↔
      k ∈ corner ∧ a ∈ fileA ∧ w ≠ a ∧ k ≠ a ∧ w ≠ k ∧
        ¬ InCheck (board w k a) turn.opponent := by
  constructor
  · rintro ⟨hk, ha, wa, ka, far, safe⟩
    have wk := separated far
    refine ⟨hk, ha, wa, ka, wk, ?_⟩
    cases turn with
    | white => exact mt (black_check wk wa).mp (not_or.mpr ⟨far, safe rfl⟩)
    | black => exact mt (white_check wk).mp far
  · rintro ⟨hk, ha, wa, ka, wk, safe⟩
    refine ⟨hk, ha, wa, ka, ?_⟩
    cases turn with
    | white =>
      have h := not_or.mp (mt (black_check wk wa).mpr safe)
      exact ⟨h.1, fun _ => h.2⟩
    | black => exact ⟨mt (white_check wk).mpr safe, by simp⟩

private theorem bare {w k : Square} (far : ¬ Near w k) : OnlyNonAdjacentKings (board w k k) := by
  refine ⟨?_, mt (white_check (separated far)).mp far, ?_⟩
  · intro s p h
    simp only [board] at h
    split at h
    · rw [← Option.some.inj h]
    split at h
    · rw [← Option.some.inj h]
    · simp_all
  · rw [black_check (separated far) (separated far)]
    simp [far, Threat, fileDiff]

private theorem noCastle {w k a : Square} {turn : Color} {m : Move} :
    ¬ IsCastleMove (position w k a turn) m := by
  cases turn <;> simp [IsCastleMove, position, effectiveCastling, CastlingRights.none]

private theorem black_board {w k a t : Square}
    (wk : w ≠ k) (ka : k ≠ a) (wt : w ≠ t) (step : Near k t) :
    (applyMove (position w k a .black) ⟨k, t, none⟩).board = board w t a := by
  have h2 : (fileDiff k t).natAbs ≠ 2 := Nat.ne_of_lt (Nat.lt_succ_of_le step.1)
  change applyBoard (board w k a) _ = _
  rw [applyBoard, show board w k a k = some ⟨.black, .king⟩ by simp [board, wk.symm]]
  simp only [h2, and_false, ↓reduceIte, reduceCtorEq, false_and]
  apply Board.ext
  intro sq
  by_cases ht : sq = t
  · subst sq; simp [board, wt.symm]
  by_cases hk : sq = k
  · subst sq; simp [board, wk.symm, ht, ka]
  simp [board, Board.set, ht, hk]

private theorem black_step {w k a t : Square} (h : Admissible w k a .black)
    (ht : t ∈ corner) (ne : k ≠ t) (step : Near k t) (safe : Safe w a t) :
    IsLegalMove (position w k a .black) ⟨k, t, none⟩ ∧
    Next table (applyMove (position w k a .black) ⟨k, t, none⟩) := by
  obtain ⟨_, ha, wa, ka, far, _⟩ := h
  have wk := separated far
  have wt := separated safe.1
  have hb := black_board (a := a) wk ka wt step
  constructor
  · refine ⟨⟨ne, ?_, ?_⟩, ?_⟩
    · by_cases cap : t = a <;> simp [position, board, wt.symm, ne.symm, cap, wa.symm, ka.symm, Color.opponent]
    · simp only [position, show board w k a k = some ⟨.black, .king⟩ by simp [board, wk.symm]]
      exact ⟨trivial, Or.inl ⟨trivial, ne, step⟩⟩
    · rw [hb]
      exact mt (black_check wt wa).mp (not_or.mpr safe)
  · by_cases cap : t = a
    · subst t
      exact Or.inr (hb.symm ▸ bare safe.1)
    · exact Or.inl (covers ⟨w, t, a, hb, ht, ha, wa, cap, safe.1, fun _ => safe.2⟩)

private theorem black_dest {w k a : Square} {m : Move}
    (h : Admissible w k a .black) (hm : IsLegalMove (position w k a .black) m) :
    k ≠ m.toSq ∧ Near k m.toSq ∧ Safe w a m.toSq := by
  obtain ⟨_, _, wa, ka, far, _⟩ := h
  have wk := separated far
  rcases hm with ⟨⟨ne, target, src⟩, notCheck⟩
  rcases m with ⟨fromSq, t, promo⟩
  simp only [position] at src target ne
  have wt : w ≠ t := by
    rintro rfl
    simp [board] at target
  cases hf : board w k a fromSq with
  | none => simp [hf] at src
  | some pc =>
    rw [hf] at src
    obtain ⟨color, hc⟩ := src
    rcases occupant hf with ⟨_, rfl⟩ | ⟨hk, rfl⟩ | ⟨_, rfl⟩ <;> try contradiction
    subst k
    have norm := Or.resolve_right hc noCastle
    have hn : promo = none := norm.1
    subst promo
    have step : Near fromSq t := norm.2.2
    rw [black_board wk ka wt step] at notCheck
    exact ⟨ne, step, not_or.mp (mt (black_check wt wa).mpr notCheck)⟩

-- A pawn on the a-file cannot attack a8 or a7.
private theorem safe_file : ∀ a ∈ fileA, ¬ Threat a a8 ∧ ¬ Threat a a7 := by decide

-- From either neighboring corner square the king can return to a8.
private theorem return_corner : ∀ k ∈ corner, k ≠ a8 →
    Near k a8 ∧ ∀ w, ¬ Near w k → ¬ Near w a8 := by decide

-- The only third destination from a8 is b7. A white king that covers a7
-- covers b7 as well.
private theorem exits : ∀ t, a8 ≠ t → Near a8 t →
    t = b8 ∨ ∀ w, Near w a7 → Near w t := by decide

private theorem black_valid {w k a : Square} (h : Admissible w k a .black) :
    ValidAt .black table (position w k a .black) (prescription w k a) := by
  have ha := safe_file a h.2.1
  have far := h.2.2.2.2.1
  rw [ValidAt.eq_def, if_pos (show (position w k a .black).sideToMove = .black from rfl)]
  unfold prescription
  by_cases ne : k ≠ a8
  · rw [if_pos ne]
    obtain ⟨step, safe⟩ := return_corner k h.1 ne
    exact black_step h (by decide : a8 ∈ corner) ne step ⟨safe w far, ha.1⟩
  · rw [if_neg ne]
    have hk := Decidable.not_not.mp ne
    subst k
    by_cases hb : Safe w a b8
    · rw [if_pos hb]
      exact black_step h (by decide : b8 ∈ corner) (by decide) (by decide) hb
    rw [if_neg hb]
    by_cases ha7 : Safe w a a7
    · rw [if_pos ha7]
      exact black_step h (by decide : a7 ∈ corner) (by decide) (by decide) ha7
    · rw [if_neg ha7]
      refine ⟨?_, ?_⟩
      · exact mt (black_check (separated far) h.2.2.1).mp (not_or.mpr ⟨far, ha.1⟩)
      · rintro ⟨m, hm⟩
        obtain ⟨ne, step, safe⟩ := black_dest h hm
        rcases exits _ ne step with ht | cover
        · exact hb (ht ▸ safe)
        · exact ha7 ⟨fun near => safe.1 (cover w near), ha.2⟩

private theorem white_target {w k a : Square} {m : Move}
    (hm : IsLegalMove (position w k a .white) m) :
    board w k a m.toSq = none ∧ w ≠ m.toSq ∧ k ≠ m.toSq ∧ a ≠ m.toSq := by
  have he : board w k a m.toSq = none := by
    have target := hm.1.2.1
    simp only [position] at target
    cases h : board w k a m.toSq with
    | none => rfl
    | some pc =>
      rw [h] at target
      rcases occupant h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Color.opponent] at target
  refine ⟨he, ?_⟩
  simp only [board] at he
  split at he <;> try contradiction
  split at he <;> try contradiction
  split at he <;> try contradiction
  exact ⟨Ne.symm ‹_›, Ne.symm ‹_›, Ne.symm ‹_›⟩

private theorem white_king {w k a t : Square} (h : Admissible w k a .white)
    (hm : IsLegalMove (position w k a .white) ⟨w, t, none⟩) (step : Near w t) :
    Next table (applyMove (position w k a .white) ⟨w, t, none⟩) := by
  obtain ⟨hk, ha, wa, ka, far, _⟩ := h
  have wk := separated far
  obtain ⟨_, _, kt, pawnNe⟩ := white_target hm
  have h2 : (fileDiff w t).natAbs ≠ 2 := Nat.ne_of_lt (Nat.lt_succ_of_le step.1)
  have hb : (applyMove (position w k a .white) ⟨w, t, none⟩).board = board t k a := by
    change applyBoard (board w k a) _ = _
    rw [applyBoard, show board w k a w = some ⟨.white, .king⟩ by simp [board]]
    simp only [h2, and_false, ↓reduceIte, reduceCtorEq, false_and]
    apply Board.ext
    intro sq
    by_cases ht : sq = t
    · subst sq; simp [board]
    by_cases hw : sq = w
    · subst sq; simp [board, wk, ht, wa]
    simp [board, Board.set, ht, hw]
  have live := hm.2
  rw [hb] at live
  have far' : ¬ Near t k := mt (white_check kt.symm).mpr live
  exact Or.inl (covers ⟨t, k, a, hb, hk, ha, pawnNe.symm, ka, far',
    by simp [position, applyMove, Color.opponent]⟩)

-- A single push cannot promote. On a7 the pawn would already check a
-- king on b8, and a king on a8 blocks the push. Double pushes start on a2.
private theorem push_stays : ∀ k ∈ corner, ∀ a ∈ fileA, ∀ t : Square,
    a ≠ k → k ≠ t → ¬ Threat a k → fileDiff a t = 0 →
    (rankDiff a t = 1 ∨ (rankDiff a t = 2 ∧ a.rank = pawnStartRank .white)) →
    t ∈ fileA := by decide

private theorem white_pawn {w k a t : Square} {promo : Option PromotionPiece}
    (h : Admissible w k a .white)
    (hm : IsLegalMove (position w k a .white) ⟨a, t, promo⟩)
    (pawn : IsPseudoLegalPawnMove (position w k a .white) ⟨a, t, promo⟩) :
    Next table (applyMove (position w k a .white) ⟨a, t, promo⟩) := by
  obtain ⟨hk, ha, wa, ka, far, threat⟩ := h
  obtain ⟨empty, wt, kt, _⟩ := white_target hm
  rcases pawn with ⟨_, promotion, steps⟩
  have push : fileDiff a t = 0 ∧
      (rankDiff a t = 1 ∨ (rankDiff a t = 2 ∧ a.rank = pawnStartRank .white)) := by
    rcases steps with ⟨f, r, _⟩ | ⟨f, r, start, _⟩ | ⟨_, _, cap⟩ | ep
    · exact ⟨f, .inl r⟩
    · exact ⟨f, .inr ⟨r, start⟩⟩
    · simp only [position, empty] at cap
    · simp [IsEnPassantMove, position] at ep
  have ht := push_stays k hk a ha t ka.symm kt (threat rfl) push.1 push.2
  have rank : ∀ x ∈ fileA, x.rank ≠ pawnPromoRank .white := by decide
  have noPromo : promo = none := by
    cases promo with
    | none => rfl
    | some _ => exact absurd (promotion.mpr rfl) (rank t ht)
  subst promo
  have hb : (applyMove (position w k a .white) ⟨a, t, none⟩).board = board w k t := by
    change applyBoard (board w k a) _ = _
    rw [applyBoard, show board w k a a = some ⟨.white, .pawn⟩ by simp [board, wa.symm, ka.symm]]
    simp only [push.1, Int.natAbs_zero, reduceCtorEq, false_and, ↓reduceIte, Nat.zero_ne_one]
    apply Board.ext
    intro sq
    by_cases heq : sq = t
    · subst sq; simp [board, Ne.symm wt, Ne.symm kt]
    by_cases he : sq = a
    · subst sq; simp [board, wa.symm, ka.symm, heq]
    simp [board, Board.set, heq, he]
  exact Or.inl (covers ⟨w, k, t, hb, hk, ht, wt, kt, far,
    by simp [position, applyMove, Color.opponent]⟩)

private theorem white_valid {w k a : Square} (h : Admissible w k a .white) :
    AllReplies table (position w k a .white) := by
  rintro ⟨x, t, promo⟩ hm
  have src := hm.1.2.2
  simp only [position] at src
  cases hf : board w k a x with
  | none => simp [hf] at src
  | some pc =>
    rw [hf] at src
    obtain ⟨color, kind⟩ := src
    rcases occupant hf with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · have step := Or.resolve_right kind noCastle
      have hp : promo = none := step.1
      subst promo
      exact white_king h hm step.2.2
    · contradiction
    · exact white_pawn h hm kind

/-- All rows pass the very same checks used by the executable verifier. -/
theorem valid : Valid .black table := by
  intro e he
  obtain ⟨w, k, a, turn, h, rfl⟩ := mem_table.mp he
  cases turn with
  | white => exact ⟨rfl, white_valid h⟩
  | black => exact black_valid h

theorem accepted {p : Position} (hp : Inside p) : check .black table p = true :=
  decide_eq_true (show Covers table p ∧ Valid .black table from ⟨covers hp, valid⟩)

/-- Give the search just the candidate positions, without any moves. -/
def seed : Table := table.map (fun e => ⟨e.position, none⟩)

/-- The fixed point recovers the entire region even without the prescriptions.
    The discovered moves may differ from the corner rule. -/
theorem search_accepted {p : Position} (hp : Inside p) :
    check .black (search .black seed) p = true := by
  have sub : Within table seed := by
    rintro q ⟨e, he, eq⟩
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, eq⟩
  have start := (search_greatest .black seed).2 table valid sub p (covers hp)
  exact decide_eq_true (show Covers (search .black seed) p ∧ Valid .black (search .black seed)
    from ⟨start, search_valid _ _⟩)

/-- Read the prescribed king move from the checked table. -/
def defend : Strategy .black := strategy .black table

/-- Black cannot be forced to lose from any admissible placement or turn,
    regardless of the halfmove clock, repetition history or raw position flags. -/
theorem non_losing {s : GameState} (hs : Inside s.position) :
    ForcesAtLeastDraw .black defend s :=
  sound (accepted hs)

/-- The automatically selected moves give the same guarantee. -/
theorem search_non_losing {s : GameState} (hs : Inside s.position) :
    ForcesAtLeastDraw .black (strategy .black (search .black seed)) s :=
  sound (search_accepted hs)

end SolveChess.Corner
