import SolveChess.Cells.Board

/-! # Legal moves for every placement of the kings

A move of a background piece is legal for exactly the pairs of kings that
leave its path free and do not leave the mover in check. A king step is
legal when it lands on a square the mover may enter and is not in check
there. Castling never occurs, because a cell has no castling rights.
-/

namespace SolveChess.Cells

open Fast

/-- `p` shows the background `S` with the kings of `K`, without castling
    rights. -/
structure Shows (p : Position) (S : Board) (K : Kings) (c : Color) : Prop where
  board : p.board = place S K
  turn : p.sideToMove = c
  rights : effectiveCastling p = .none
  clean : NoKing S
  fit : Fits S K

/-- The background alone, as a position for the move rules. -/
def bare (S : Board) (c : Color) (ep : Option Square) : Position := ⟨S, c, .none, ep⟩

/-- The squares a move needs free of kings. -/
def lane (k : PieceKind) (m : Move) : List Square :=
  m.toSq :: match k with
    | .knight => []
    | _ => betweenN m.fromSq m.toSq

variable {p : Position} {S : Board} {K : Kings} {c : Color} {ep : Option Square}

theorem Shows.no_castle (h : Shows p S K c) (m : Move) : ¬ IsCastleMove p m := by
  rintro ⟨-, h'⟩
  rw [h.rights] at h'
  cases hc : p.sideToMove <;> simp [hc, CastlingRights.none] at h'

theorem targetOK_place (fit : Fits S K) (s : Square) :
    targetOK (place S K) c s = true ↔ targetOK S c s = true ∧ ∀ d, K d ≠ s := by
  rcases place_cases (S := S) fit.apart s with ⟨d, e, v⟩ | ⟨off, v⟩
  · simp only [targetOK, v]
    constructor
    · intro h; simp at h
    · intro h; exact (h.2 d e).elim
  · simp only [targetOK, v]
    exact ⟨fun h => ⟨h, off⟩, fun h => h.1⟩

/-- Knights, bishops, rooks and queens. -/
theorem pseudo_officer (h : Shows p S K c) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (np : q.kind ≠ .pawn) :
    IsPseudoLegalMove p m ↔
      IsPseudoLegalMove (bare S c ep) m ∧ ∀ d, K d ∉ lane q.kind m := by
  have nk := h.clean _ _ hq
  have at_p : p.board m.fromSq = some q := by
    rw [h.board, place_off (h.fit.off (by simp [hq])), hq]
  by_cases col : q.color = c
  · rw [pseudo_iff_attacks at_p (col.trans h.turn.symm) nk np,
      pseudo_iff_attacks (pos := bare S c ep) hq col nk np]
    simp only [h.board, h.turn, bare, targetOK_place h.fit, attacks_iff]
    have lanes : ∀ d, K d ∉ lane q.kind m ↔ K d ≠ m.toSq ∧ K d ∉ way q.kind m.fromSq m.toSq := by
      intro d
      cases hk : q.kind <;> simp_all [lane, way]
    simp only [lanes]
    constructor
    · rintro ⟨a, ⟨b, off⟩, sh, clear⟩
      refine ⟨⟨a, b, sh, fun x hx => ((place_none h.fit.apart x).mp (clear x hx)).1⟩,
        fun d => ⟨off d, fun on => ((place_none h.fit.apart _).mp (clear _ on)).2 d rfl⟩⟩
    · rintro ⟨⟨a, b, sh, clear⟩, off⟩
      exact ⟨a, ⟨b, fun d => (off d).1⟩, sh, fun x hx => (place_none h.fit.apart x).mpr
        ⟨clear x hx, fun d e => (off d).2 (e ▸ hx)⟩⟩
  · constructor
    · intro x; exact (col (by have := x.2.2; rw [at_p] at this; exact this.1.trans h.turn)).elim
    · intro x
      have := x.1.2.2
      simp only [bare, hq] at this
      exact (col this.1).elim

/-! ## Pawns -/

theorem between_step : ∀ s t : Square, (Square.fileDiff s t).natAbs ≤ 1 →
    (Square.rankDiff s t).natAbs = 1 → betweenN s t = [] := by
  intro s t f r
  have : max (s.file.val - t.file.val + (t.file.val - s.file.val))
      (s.rank.val - t.rank.val + (t.rank.val - s.rank.val)) = 1 := by
    simp only [Square.fileDiff, Square.rankDiff] at f r; omega
  simp [betweenN, this, List.range_succ]

theorem between_double : ∀ c : Color, ∀ s t : Square, Square.fileDiff s t = 0 →
    Square.rankDiff s t = 2 * pawnDir c → s.rank = pawnStartRank c →
    betweenN s t = [⟨s.file, pawnDoubleMidRank c⟩] := by
  intro c
  cases c <;> decide +kernel

/-- The ways a pawn can move, apart from en passant. -/
def Plain (S : Board) (c : Color) (m : Move) : Prop :=
  let df := Square.fileDiff m.fromSq m.toSq
  let dr := Square.rankDiff m.fromSq m.toSq
  (df = 0 ∧ dr = pawnDir c ∧ S m.toSq = none) ∨
  (df = 0 ∧ dr = 2 * pawnDir c ∧ m.fromSq.rank = pawnStartRank c ∧
    S ⟨m.fromSq.file, pawnDoubleMidRank c⟩ = none ∧ S m.toSq = none) ∨
  (df.natAbs = 1 ∧ dr = pawnDir c ∧ match S m.toSq with
    | some target => target.color = c.opponent ∧ target.kind ≠ .king
    | none => False)

theorem pawn_iff {p : Position} {m : Move} {q : Piece} (hq : p.board m.fromSq = some q)
    (pawn : q.kind = .pawn) :
    IsPseudoLegalMove p m ↔ m.fromSq ≠ m.toSq ∧ targetOK p.board p.sideToMove m.toSq = true ∧
      q.color = p.sideToMove ∧ (m.toSq.rank = pawnPromoRank p.sideToMove ↔ m.promotion.isSome) ∧
      (Plain p.board p.sideToMove m ∨ IsEnPassantMove p m) := by
  obtain ⟨qc, qk⟩ := q
  simp only at pawn
  subst pawn
  unfold IsPseudoLegalMove IsPseudoLegalPawnMove Plain
  simp only [hq, targetOK_iff]
  constructor
  · rintro ⟨a, b, d, e, f, g⟩
    refine ⟨a, b, d, f, ?_⟩
    rcases g with g | g | g | g
    · exact .inl (.inl g)
    · exact .inl (.inr (.inl g))
    · exact .inl (.inr (.inr g))
    · exact .inr g
  · rintro ⟨a, b, d, f, g⟩
    refine ⟨a, b, d, by rw [d], f, ?_⟩
    rcases g with (g | g | g) | g
    · exact .inl g
    · exact .inr (.inl g)
    · exact .inr (.inr (.inl g))
    · exact .inr (.inr (.inr g))

theorem lane_pawn (d : Color) (m : Move) :
    K d ∉ lane .pawn m ↔ K d ≠ m.toSq ∧ K d ∉ betweenN m.fromSq m.toSq := by
  simp [lane]

theorem plain_place (fit : Fits S K) (m : Move) (off : ∀ d, K d ≠ m.toSq) :
    Plain (place S K) c m ↔ Plain S c m ∧ ∀ d, K d ∉ betweenN m.fromSq m.toSq := by
  have dir : (pawnDir c).natAbs = 1 := by cases c <;> rfl
  unfold Plain
  simp only [place_off off]
  constructor
  · rintro (⟨a, b, h⟩ | ⟨a, b, r, mid, h⟩ | ⟨a, b, h⟩)
    · exact ⟨.inl ⟨a, b, h⟩, fun d => by rw [between_step _ _ (by omega) (by omega)]; simp⟩
    · have free := (place_none fit.apart _).mp mid
      refine ⟨.inr (.inl ⟨a, b, r, free.1, h⟩), fun d => ?_⟩
      rw [between_double c _ _ a b r]
      simpa using free.2 d
    · exact ⟨.inr (.inr ⟨a, b, h⟩), fun d => by rw [between_step _ _ (by omega) (by omega)]; simp⟩
  · rintro ⟨⟨a, b, h⟩ | ⟨a, b, r, mid, h⟩ | ⟨a, b, h⟩, clear⟩
    · exact .inl ⟨a, b, h⟩
    · refine .inr (.inl ⟨a, b, r, (place_none fit.apart _).mpr ⟨mid, fun d => ?_⟩, h⟩)
      have := clear d
      rw [between_double c _ _ a b r] at this
      simpa using this
    · exact .inr (.inr ⟨a, b, h⟩)

theorem ep_place (h : Shows p S K c) {m : Move} (off : ∀ d, K d ≠ m.toSq)
    (from_ : ∀ d, K d ≠ m.fromSq) (same : p.enPassant = some m.toSq ↔ ep = some m.toSq) :
    IsEnPassantMove p m ↔ IsEnPassantMove (bare S c ep) m := by
  have cap : place S K ⟨m.toSq.file, m.fromSq.rank⟩ = some ⟨c.opponent, .pawn⟩ ↔
      S ⟨m.toSq.file, m.fromSq.rank⟩ = some ⟨c.opponent, .pawn⟩ := by
    rcases place_cases (S := S) h.fit.apart ⟨m.toSq.file, m.fromSq.rank⟩ with ⟨d, e, v⟩ | ⟨-, v⟩
    · rw [v]
      have := h.fit.empty d
      rw [e] at this
      simp [this]
    · rw [v]
  unfold IsEnPassantMove
  simp only [h.board, h.turn, bare, place_off off, place_off from_, cap, same]

theorem ep_between {m : Move} (e : IsEnPassantMove p m) : betweenN m.fromSq m.toSq = [] := by
  have dir : (pawnDir p.sideToMove).natAbs = 1 := by cases p.sideToMove <;> rfl
  exact between_step _ _ (Nat.le_of_eq e.2.1) (by rw [e.2.2.1]; exact dir)

/-- Pawns. Only an en passant capture reads the target square. -/
theorem pseudo_pawn (h : Shows p S K c) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (pawn : q.kind = .pawn) (to : IsEnPassantMove p m → ep = some m.toSq)
    (back : ep = some m.toSq → p.enPassant = some m.toSq) :
    IsPseudoLegalMove p m ↔
      IsPseudoLegalMove (bare S c ep) m ∧ ∀ d, K d ∉ lane q.kind m := by
  have from_ : ∀ d, K d ≠ m.fromSq := fun d => h.fit.off (by simp [hq]) d
  have at_p : p.board m.fromSq = some q := by rw [h.board, place_off from_, hq]
  rw [pawn_iff at_p pawn, pawn_iff (p := bare S c ep) hq pawn, pawn]
  simp only [h.board, h.turn, bare, targetOK_place h.fit, lane_pawn]
  constructor
  · rintro ⟨a, ⟨b, off⟩, d, e, f | f⟩
    · have := (plain_place h.fit m off).mp f
      exact ⟨⟨a, b, d, e, .inl this.1⟩, fun x => ⟨off x, this.2 x⟩⟩
    · exact ⟨⟨a, b, d, e, .inr ((ep_place h off from_ ⟨fun _ => to f, back⟩).mp f)⟩,
        fun x => ⟨off x, by rw [ep_between f]; simp⟩⟩
  · rintro ⟨⟨a, b, d, e, f⟩, clear⟩
    have off := fun x => (clear x).1
    refine ⟨a, ⟨b, off⟩, d, e, ?_⟩
    rcases f with f | f
    · exact .inl ((plain_place h.fit m off).mpr ⟨f, fun x => (clear x).2⟩)
    · exact .inr ((ep_place h off from_ ⟨fun _ => f.2.2.2.2.1, back⟩).mpr f)

/-! ## The board after a move -/

/-- The background after one of its pieces moves. -/
def after (S : Board) (m : Move) : Board := applyBoard S m

theorem apply_place (h : Shows p S K c) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (off : ∀ d, K d ≠ m.toSq) (pseudo : IsPseudoLegalMove (bare S c ep) m) :
    applyBoard (place S K) m = place (after S m) K ∧ NoKing (after S m) ∧ Fits (after S m) K := by
  have nk := h.clean _ _ hq
  have from_ : ∀ d, K d ≠ m.fromSq := fun d => h.fit.off (by simp [hq]) d
  have kind : ∀ pk : Option PromotionPiece, (match pk with
      | some x => x.toPieceKind | none => q.kind) ≠ .king := by
    intro pk; cases pk
    · exact nk
    · exact PromotionPiece.toPieceKind_ne_king _
  have keep {B : Board} (b : NoKing B) {s : Square} {v : Option Piece}
      (hv : ∀ x, v = some x → x.kind ≠ .king) : NoKing (B.set s v) := by
    intro x y hy
    by_cases e : x = s
    · subst e; rw [Board.set_same] at hy; exact hv y hy
    · rw [Board.set_ne _ _ e] at hy; exact b x y hy
  have stay {B : Board} (b : Fits B K) {s : Square} {v : Option Piece} (o : ∀ d, K d ≠ s) :
      Fits (B.set s v) K := ⟨fun d => by rw [Board.set_ne _ _ (o d)]; exact b.empty d, b.apart⟩
  have clear : ∀ x : Piece, (none : Option Piece) = some x → x.kind ≠ .king := by
    intro x hx; cases hx
  unfold after applyBoard
  simp only [place_off from_, hq, place_off off]
  have no_king : ¬ (q.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) :=
    fun x => nk x.1
  simp only [if_neg no_king]
  by_cases e : q.kind = .pawn ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧ S m.toSq = none
  · simp only [if_pos e]
    -- An en passant capture. The captured pawn stands where no king can.
    have cap : ∀ d, K d ≠ ⟨m.toSq.file, m.fromSq.rank⟩ := by
      have := (pawn_iff (p := bare S c ep) hq e.1).mp pseudo
      rcases this.2.2.2.2 with f | f
      · unfold Plain at f
        simp only [bare, e.2.2] at f
        have := e.2.1
        rcases f with f | f | f
        · omega
        · omega
        · exact f.2.2.elim
      · have := f.2.2.2.2.2.1
        simp only [bare] at this
        exact fun d => h.fit.off (by simp [this]) d
    rw [place_set from_, place_set cap, place_set off]
    exact ⟨rfl, keep (keep (keep h.clean clear) clear) (fun x hx => by cases hx; exact nk),
      stay (stay (stay h.fit from_) cap) off⟩
  · simp only [if_neg e]
    rw [place_set from_, place_set off]
    exact ⟨rfl, keep (keep h.clean clear) (fun x hx => by cases hx; exact kind _),
      stay (stay h.fit from_) off⟩

/-- **Which kings allow a move of a background piece.** The left side asks
    for full legality on one board. The right side names the pairs. -/
theorem legal_iff (h : Shows p S K c) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (to : IsLegalMove p m → IsEnPassantMove p m → ep = some m.toSq)
    (back : ep = some m.toSq → p.enPassant = some m.toSq) :
    IsLegalMove p m ↔ IsPseudoLegalMove (bare S c ep) m ∧ (∀ d, K d ∉ lane q.kind m) ∧
      mem (checked (after S m) c (men (after S m))) K = false := by
  have split (t : IsEnPassantMove p m → ep = some m.toSq) : IsPseudoLegalMove p m ↔
      IsPseudoLegalMove (bare S c ep) m ∧ ∀ d, K d ∉ lane q.kind m := by
    by_cases pawn : q.kind = .pawn
    · exact pseudo_pawn h hq pawn t back
    · exact pseudo_officer h hq pawn
  have safe (ps : IsPseudoLegalMove (bare S c ep) m) (l : ∀ d, K d ∉ lane q.kind m) :
      InCheck (applyMove p m).board p.sideToMove ↔
        mem (checked (after S m) c (men (after S m))) K = true := by
    obtain ⟨board, nk, fit⟩ := apply_place h hq
      (fun d e => l d (by simp [lane, e])) ps
    have : (applyMove p m).board = place (after S m) K := by
      simp only [applyMove, h.board, board]
    rw [this, h.turn, mem_checked nk fit]
  constructor
  · intro leg
    have ps := (split (to leg)).mp leg.1
    refine ⟨ps.1, ps.2, ?_⟩
    exact Bool.eq_false_iff.mpr fun yes => leg.2 ((safe ps.1 ps.2).mpr yes)
  · rintro ⟨ps, l, no⟩
    have ep_ok : IsEnPassantMove p m → ep = some m.toSq := by
      intro e
      -- A pawn on the same squares captures en passant in the background too.
      have f : IsEnPassantMove (bare S c (some m.toSq)) m :=
        (ep_place h (fun d x => l d (by simp [lane, x])) (fun d => h.fit.off (by simp [hq]) d)
          ⟨fun _ => rfl, fun _ => e.2.2.2.2.1⟩).mp e
      have pawn : q.kind = .pawn := by
        have := f.1; simp only [bare, hq] at this; cases this; rfl
      rcases ((pawn_iff (p := bare S c ep) hq pawn).mp ps).2.2.2.2 with g | g
      · have none_ : S m.toSq = none := f.2.2.2.1
        have dir : (pawnDir c).natAbs = 1 := by cases c <;> rfl
        have one : (Square.fileDiff m.fromSq m.toSq).natAbs = 1 := f.2.1
        unfold Plain at g
        simp only [bare, none_] at g
        rcases g with g | g | g
        · omega
        · omega
        · exact g.2.2.elim
      · exact g.2.2.2.2.1
    exact ⟨(split ep_ok).mpr ⟨ps, l⟩, fun chk => by rw [(safe ps l).mp chk] at no; cases no⟩

/-! ## King steps -/

theorem step_board (h : Shows p S K c) {t : Square} (near : Near (K c) t)
    (ok : targetOK S c t = true) (off : K c.opponent ≠ t) :
    applyBoard (place S K) ⟨K c, t, none⟩ = place (S.set t none) (K.move c t) ∧
      NoKing (S.set t none) ∧ Fits (S.set t none) (K.move c t) := by
  have fit : Fits (S.set t none) (K.move c t) := by
    refine ⟨fun d => ?_, ?_⟩
    · by_cases e : K.move c t d = t
      · rw [e, Board.set_same]
      · rw [Board.set_ne _ _ e]
        by_cases dc : d = c
        · subst dc; simp at e
        · simp only [Kings.move, dc, if_false]; exact h.fit.empty d
    · cases c <;> simp [Kings.move, Color.opponent] at off ⊢
      · exact fun x => off x.symm
      · exact off
  refine ⟨?_, ?_, fit⟩
  · rw [applyBoard_normal (place_king h.fit.apart c) (by
        have := near.2.1; rintro ⟨-, x⟩; simp only at x; omega) (by simp)]
    apply Board.ext
    intro x
    have a := h.fit.apart
    have b := near.1
    have under : x = K c → S x = none := fun e => e ▸ h.fit.empty c
    simp only [place, Board.set, Kings.move]
    cases c <;> simp only [Color.opponent] at off <;> grind
  · intro x y hy
    by_cases e : x = t
    · subst e; rw [Board.set_same] at hy; cases hy
    · rw [Board.set_ne _ _ e] at hy; exact h.clean x y hy

theorem king_iff (h : Shows p S K c) {m : Move} (hm : m.fromSq = K c) :
    IsLegalMove p m ↔ m.promotion = none ∧ Near (K c) m.toSq ∧ targetOK S c m.toSq = true ∧
      K c.opponent ≠ m.toSq ∧
      mem (checked (S.set m.toSq none) c (men (S.set m.toSq none))) (K.move c m.toSq) = false := by
  have at_p : p.board m.fromSq = some ⟨c, .king⟩ := by
    rw [h.board, hm, place_king h.fit.apart]
  have pseudo : IsPseudoLegalMove p m ↔ m.promotion = none ∧ Near (K c) m.toSq ∧
      targetOK S c m.toSq = true ∧ K c.opponent ≠ m.toSq := by
    rw [pseudo_king_iff at_p h.turn.symm rfl, h.board, h.turn, targetOK_place h.fit, hm,
      mem_kingSquares]
    constructor
    · rintro (⟨a, b, d, off⟩ | castle)
      · exact ⟨a, b, d, off _⟩
      · exact (h.no_castle m castle).elim
    · rintro ⟨a, b, d, off⟩
      refine .inl ⟨a, b, d, fun x => ?_⟩
      by_cases e : x = c
      · subst e; exact b.1
      · have : x = c.opponent := by cases x <;> cases c <;> simp_all [Color.opponent]
        subst this; exact off
  have safe (a : m.promotion = none) (n : Near (K c) m.toSq) (t : targetOK S c m.toSq = true)
      (o : K c.opponent ≠ m.toSq) : InCheck (applyMove p m).board p.sideToMove ↔
        mem (checked (S.set m.toSq none) c (men (S.set m.toSq none))) (K.move c m.toSq) = true := by
    obtain ⟨board, nk, fit⟩ := step_board h n t o
    have : m = ⟨K c, m.toSq, none⟩ := by cases m; simp_all
    have : (applyMove p m).board = place (S.set m.toSq none) (K.move c m.toSq) := by
      simp only [applyMove, h.board]
      rw [this]; exact board
    rw [this, h.turn, mem_checked nk fit]
  constructor
  · intro leg
    obtain ⟨a, n, t, o⟩ := pseudo.mp leg.1
    exact ⟨a, n, t, o, Bool.eq_false_iff.mpr fun yes => leg.2 ((safe a n t o).mpr yes)⟩
  · rintro ⟨a, n, t, o, no⟩
    exact ⟨pseudo.mpr ⟨a, n, t, o⟩, fun chk => by rw [(safe a n t o).mp chk] at no; cases no⟩

/-! ## The position after a move -/

theorem rights_after {p : Position} (h : effectiveCastling p = .none) (m : Move) :
    effectiveCastling (applyMove p m) = .none := by
  have gone : (applyMove p m).castling = .none := by simp only [applyMove, h]; rfl
  simp [effectiveCastling, gone, CastlingRights.none]

theorem Shows.piece (h : Shows p S K c) {m : Move} {q : Piece} (hq : S m.fromSq = some q)
    (off : ∀ d, K d ∉ lane q.kind m) (ps : IsPseudoLegalMove (bare S c ep) m) :
    Shows (applyMove p m) (after S m) K c.opponent := by
  obtain ⟨board, nk, fit⟩ := apply_place h hq (fun d e => off d (by simp [lane, e])) ps
  exact ⟨by simp only [applyMove, h.board, board], by simp [applyMove, h.turn],
    rights_after h.rights m, nk, fit⟩

theorem Shows.step (h : Shows p S K c) {t : Square} (near : Near (K c) t)
    (ok : targetOK S c t = true) (off : K c.opponent ≠ t) :
    Shows (applyMove p ⟨K c, t, none⟩) (S.set t none) (K.move c t) c.opponent := by
  obtain ⟨board, nk, fit⟩ := step_board h near ok off
  exact ⟨by simp only [applyMove, h.board, board], by simp [applyMove, h.turn],
    rights_after h.rights _, nk, fit⟩

end SolveChess.Cells
