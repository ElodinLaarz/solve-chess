import SolveChess.Simulation
import SolveChess.FastMoves
import SolveChess.BoundPlay

/-! # A lone king holds the corner against any number of wrong bishops

White has only a king, on or beside a bottom corner. Black has a king, any
number of pawns on the corner's file and any number of bishops that cannot
reach the color of the corner. White never loses.

The harder game keeps the two kings, the turn and whether a black piece
stands on the corner. It forgets every bishop and pawn, so all of them may
go anywhere they are allowed to stand. Black may also move the king to any
square away from White's, or pass. White steps into the corner whenever
possible and otherwise next to it.
-/

namespace SolveChess.WrongBishop

open Bounds Frozen Fast

/-- a1 or h1. -/
def corner (right : Bool) : Square := ⟨if right then 7 else 0, 0⟩

def near (s t : Square) : Bool :=
  decide (s ≠ t) && decide ((Square.fileDiff s t).natAbs ≤ 1) &&
    decide ((Square.rankDiff s t).natAbs ≤ 1)

def tint (s : Square) : Nat := (s.file.val + s.rank.val) % 2

structure State where
  white : Square
  black : Square
  turn : Color
  /-- A black piece other than the king stands on the corner. -/
  prize : Bool

/-- What a square may hold. -/
def allowed (right : Bool) (w b s : Square) : Option Piece → Bool
  | none => true
  | some ⟨.white, .king⟩ => decide (s = w)
  | some ⟨.white, _⟩ => false
  | some ⟨.black, .king⟩ => decide (s = b)
  | some ⟨.black, .bishop⟩ => decide (tint s ≠ tint (corner right)) || decide (s = corner right)
  | some ⟨.black, .pawn⟩ => decide (s.file = (corner right).file) && decide (s.rank.val ≠ 0)
  | some ⟨.black, _⟩ => decide (s = corner right)

def taken : Option Piece → Bool
  | some ⟨.black, .king⟩ => false
  | some ⟨.black, _⟩ => true
  | _ => false

/-- What a state says about a position. -/
structure Fits (right : Bool) (p : Position) (a : State) : Prop where
  white : p.board a.white = some ⟨.white, .king⟩
  black : p.board a.black = some ⟨.black, .king⟩
  rest : ∀ s, allowed right a.white a.black s (p.board s) = true
  turn : a.turn = p.sideToMove
  prize : a.prize = taken (p.board (corner right))

def find (p : Position) (c : Color) : Option Square :=
  Square.all.find? fun s => decide (p.board s = some ⟨c, .king⟩)

def encode (right : Bool) (p : Position) : Option State :=
  match find p .white, find p .black with
  | some w, some b =>
    if Square.all.all fun s => allowed right w b s (p.board s) then
      some ⟨w, b, p.sideToMove, taken (p.board (corner right))⟩ else none
  | _, _ => none

theorem find_some {p : Position} {c : Color} {s : Square} (h : find p c = some s) :
    p.board s = some ⟨c, .king⟩ := by
  have := List.find?_some (p := fun s => decide (p.board s = some ⟨c, .king⟩)) h
  exact of_decide_eq_true this

theorem encode_iff {right : Bool} {p : Position} {a : State} :
    encode right p = some a ↔ Fits right p a := by
  constructor
  · intro h
    unfold encode at h
    split at h
    · rename_i w b hw hb
      split at h
      · rename_i all
        cases h
        exact ⟨find_some hw, find_some hb,
          fun s => List.all_eq_true.mp all s (Square.mem_all s), rfl, rfl⟩
      · cases h
    · cases h
  · intro h
    have one (c : Color) (k : Square) (hk : p.board k = some ⟨c, .king⟩)
        (only : ∀ s, p.board s = some ⟨c, .king⟩ → s = k) : find p c = some k := by
      cases f : find p c with
      | none =>
        have := List.find?_eq_none.mp f k (Square.mem_all k)
        simp [hk] at this
      | some s => rw [only s (find_some f)]
    have w := one .white a.white h.white fun s hs => by
      have := h.rest s; rw [hs] at this; exact of_decide_eq_true this
    have b := one .black a.black h.black fun s hs => by
      have := h.rest s; rw [hs] at this; exact of_decide_eq_true this
    unfold encode
    rw [w, b]
    have all : (Square.all.all fun s => allowed right a.white a.black s (p.board s)) = true :=
      List.all_eq_true.mpr fun s _ => h.rest s
    simp only [all, if_true]
    rw [← h.turn, ← h.prize]

def safe (right : Bool) (a : State) : Bool :=
  (decide (a.white = corner right) || near a.white (corner right)) &&
    decide (a.white ≠ a.black) && !near a.white a.black &&
    (decide (a.turn = .white) || !a.prize)

/-- White's king stays put and the kings stay apart. Nothing else is asked
    of Black, so this allows passes and jumps that chess does not. -/
def attacks (a a' : State) : Prop :=
  a'.white = a.white ∧ a'.turn = .white ∧ a.white ≠ a'.black ∧ near a.white a'.black = false

variable {right : Bool} {p : Position} {a : State}

theorem near_iff {s t : Square} : near s t = true ↔ PieceAttacks Board.empty ⟨.white, .king⟩ s t := by
  simp [near, PieceAttacks, and_assoc]

theorem king_attacks {B : Board} {c : Color} {s t : Square} :
    PieceAttacks B ⟨c, .king⟩ s t ↔ near s t = true := by
  simp [near, PieceAttacks, and_assoc]

theorem near_comm (s t : Square) : near s t = near t s := by
  simp only [near, Square.fileDiff, Square.rankDiff]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨n, f⟩, r⟩ <;> exact ⟨⟨n.symm, by omega⟩, by omega⟩

/-- Squares around a corner touch each other. -/
theorem corner_clique : ∀ right, ∀ w b : Square, near w (corner right) = true → w ≠ b →
    near w b = false → b ≠ corner right ∧ near b (corner right) = false := by
  intro right
  cases right <;> decide +kernel

/-- Nothing of Black's attacks a corner it does not stand on. -/
theorem corner_quiet {B : Board} {w b : Square}
    (rest : ∀ s, allowed right w b s (B s) = true)
    (far : near b (corner right) = false) : ¬ IsAttacked B .black (corner right) := by
  rintro ⟨s, att⟩
  have ok := rest s
  cases hs : B s with
  | none => simp [hs] at att
  | some q =>
    rw [hs] at att ok
    obtain ⟨col, att⟩ := att
    obtain ⟨c, k⟩ := q
    simp only at col
    subst col
    cases k with
    | king =>
      have : s = b := of_decide_eq_true ok
      subst this
      rw [king_attacks.mp att] at far; cases far
    | bishop =>
      simp only [allowed, Bool.or_eq_true, decide_eq_true_eq] at ok
      rcases ok with ok | rfl
      · have d := att.2.1
        simp only [Square.fileDiff, Square.rankDiff, tint] at d ok
        omega
      · exact att.1 rfl
    | pawn =>
      simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at ok
      have d := att.2.1
      simp only [Square.fileDiff, ok.1] at d
      omega
    | queen | rook | knight =>
      have : s = corner right := of_decide_eq_true ok
      subst this
      exact att.1 rfl

theorem no_castle (h : Fits right p a) (m : Move) : ¬ IsCastleMove p m := by
  have none_ : ∀ c, ∀ s : Square, p.board s = some ⟨c, .rook⟩ → c = .black ∧ s = corner right := by
    intro c s hs
    have := h.rest s
    rw [hs] at this
    cases c
    · cases this
    · exact ⟨rfl, of_decide_eq_true this⟩
  rintro ⟨-, castle⟩
  cases turn : p.sideToMove <;> simp only [turn] at castle <;> rcases castle with c | c <;>
    (have c := c.1; simp only [effectiveCastling, decide_eq_true_eq] at c
     have := none_ _ _ c.2.2)
  · cases this.1
  · cases this.1
  · have := congrArg (·.rank.val) this.2; simp [corner, Square.h8] at this
  · have := congrArg (·.rank.val) this.2; simp [corner, Square.a8] at this

/-- What changes when one piece moves and nothing is captured en passant. -/
theorem allowed_set {B : Board} {w b w' b' from_ to_ : Square} {q : Piece}
    (rest : ∀ s, allowed right w b s (B s) = true)
    (same : ∀ s, s ≠ from_ → s ≠ to_ → allowed right w b s (B s) = true →
      allowed right w' b' s (B s) = true)
    (put : allowed right w' b' to_ (some q) = true) (s : Square) :
    allowed right w' b' s (((B.set from_ none).set to_ (some q)) s) = true := by
  by_cases t : s = to_
  · subst t; rw [Board.set_same]; exact put
  rw [Board.set_ne _ _ t]
  by_cases f : s = from_
  · subst f; rw [Board.set_same]; rfl
  rw [Board.set_ne _ _ f]
  exact same s f t (rest s)

/-- White has nothing but a king. -/
theorem white_moves (h : Fits right p a) (turn : p.sideToMove = .white) {m : Move}
    (leg : IsLegalMove p m) : m = ⟨a.white, m.toSq, none⟩ ∧ near a.white m.toSq = true ∧
      targetOK p.board .white m.toSq = true := by
  have from_ := leg.1.2.2
  cases hs : p.board m.fromSq with
  | none => simp [hs] at from_
  | some q =>
    have ok := h.rest m.fromSq
    rw [hs] at from_ ok
    obtain ⟨c, k⟩ := q
    have col : c = .white := from_.1.trans turn
    subst col
    cases k <;> try (cases ok; done)
    have src : m.fromSq = a.white := of_decide_eq_true ok
    rcases (pseudo_king_iff hs turn.symm rfl).mp leg.1 with ⟨prom, dst, ok⟩ | castle
    · have d := mem_kingSquares.mp dst
      rw [turn] at ok
      refine ⟨by cases m; simp_all, ?_, ok⟩
      rw [← src]
      simp only [near, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨d.1, d.2.1⟩, d.2.2⟩
    · exact (no_castle h m castle).elim

theorem step_board (h : Fits right p a) {t : Square} (n : near a.white t = true) :
    (applyMove p ⟨a.white, t, none⟩).board =
      (p.board.set a.white none).set t (some ⟨.white, .king⟩) := by
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at n
  exact applyBoard_normal (m := ⟨a.white, t, none⟩) h.white
    (by rintro ⟨-, x⟩; simp only at x; omega) (by rintro ⟨x, -⟩; cases x)

/-- A king step onto a square Black's king does not guard. -/
theorem step_fits (h : Fits right p a) (turn : p.sideToMove = .white) {t : Square}
    (n : near a.white t = true) (off : t ≠ a.black) (apart : a.white ≠ a.black) :
    Fits right (applyMove p ⟨a.white, t, none⟩)
      ⟨t, a.black, .black, taken ((applyMove p ⟨a.white, t, none⟩).board (corner right))⟩ := by
  have board := step_board h n
  refine ⟨by rw [board, Board.set_same], ?_, fun s => ?_, by simp [applyMove, turn, Color.opponent],
    rfl⟩
  · rw [board, Board.set_ne _ _ off.symm, Board.set_ne _ _ apart.symm, h.black]
  · rw [board]
    refine allowed_set h.rest (fun s f t' ok => ?_) (by simp [allowed]) s
    cases hs : p.board s with
    | none => rfl
    | some q =>
      rw [hs] at ok
      obtain ⟨c, k⟩ := q
      cases c <;> cases k <;> simp [allowed] at ok ⊢ <;> first | exact ok | exact (f ok).elim

/-- After a legal step the kings stand apart. -/
theorem step_apart (h : Fits right p a) (turn : p.sideToMove = .white) {t : Square}
    (n : near a.white t = true) (off : t ≠ a.black) (apart : a.white ≠ a.black)
    (leg : IsLegalMove p ⟨a.white, t, none⟩) : near t a.black = false := by
  have fit := step_fits h turn n off apart
  apply Bool.eq_false_iff.mpr
  intro close
  refine leg.2 ?_
  rw [turn]
  refine ⟨t, fit.white, a.black, ?_⟩
  rw [fit.black]
  exact ⟨rfl, king_attacks.mpr (by rw [near_comm]; exact close)⟩

/-- White can step into a corner from next to it. -/
theorem corner_legal (h : Fits right p a) (turn : p.sideToMove = .white)
    (n : near a.white (corner right) = true) (apart : a.white ≠ a.black)
    (far : near a.white a.black = false) : IsLegalMove p ⟨a.white, corner right, none⟩ := by
  obtain ⟨off, quiet⟩ := corner_clique right _ _ n apart far
  have fit := step_fits h turn n off.symm apart
  have target : targetOK p.board p.sideToMove (corner right) = true := by
    rw [targetOK_iff, turn]
    have ok := h.rest (corner right)
    cases hs : p.board (corner right) with
    | none => trivial
    | some q =>
      rw [hs] at ok
      obtain ⟨c, k⟩ := q
      cases c <;> cases k <;> simp [allowed, Color.opponent] at ok ⊢
      · simp [near, ok] at n
      · exact off ok.symm
  refine ⟨(pseudo_king_iff h.white turn.symm rfl).mpr (.inl ⟨rfl, ?_, target⟩), ?_⟩
  · simp only [near, Bool.and_eq_true, decide_eq_true_eq] at n
    exact mem_kingSquares.mpr ⟨n.1.1, n.1.2, n.2⟩
  · rw [turn]
    rintro ⟨k, hk, att⟩
    have : k = corner right := by
      have := fit.rest k; rw [hk] at this; exact of_decide_eq_true this
    subst this
    exact corner_quiet fit.rest quiet att

/-- Where Black's move leads. The king may move, a bishop keeps its color
    and a pawn keeps its file. -/
theorem black_moves (h : Fits right p a) (turn : p.sideToMove = .black) (np : a.prize = false)
    {m : Move} (leg : IsLegalMove p m) : ∃ b, b ≠ a.white ∧
      (∀ s, allowed right a.white b s ((applyMove p m).board s) = true) ∧
      (applyMove p m).board a.white = some ⟨.white, .king⟩ ∧
      (applyMove p m).board b = some ⟨.black, .king⟩ := by
  have empty : taken (p.board (corner right)) = false := h.prize ▸ np
  have from_ := leg.1.2.2
  have to_ := leg.1.2.1
  have ne := leg.1.1
  have apart : a.white ≠ a.black := by
    intro e; have := h.white; rw [e, h.black] at this; cases this
  -- White has no other piece, so Black captures nothing.
  have open_ : p.board m.toSq = none := by
    cases hs : p.board m.toSq with
    | none => rfl
    | some q =>
      have ok := h.rest m.toSq
      rw [hs] at ok to_
      obtain ⟨c, k⟩ := q
      have col : c = .white := by have := to_.1; rw [turn] at this; exact this
      subst col
      cases k <;> try (cases ok; done)
      exact (to_.2 rfl).elim
  have to_w : a.white ≠ m.toSq := by intro e; rw [← e, h.white] at open_; cases open_
  have to_b : a.black ≠ m.toSq := by intro e; rw [← e, h.black] at open_; cases open_
  cases hs : p.board m.fromSq with
  | none => simp [hs] at from_
  | some q =>
    have ok := h.rest m.fromSq
    rw [hs] at from_ ok
    obtain ⟨c, k⟩ := q
    have col : c = .black := from_.1.trans turn
    subst col
    have w_from : a.white ≠ m.fromSq := by intro e; rw [← e, h.white] at hs; cases hs
    -- An officer on the corner would be a prize.
    have officer (e : m.fromSq = corner right) (nk : k ≠ .king) : False := by
      rw [← e, hs] at empty
      cases k <;> simp [taken] at empty nk
    -- Every move below replaces one square by another.
    have finish (b : Square) (k' : PieceKind)
        (board : (applyMove p m).board =
          (p.board.set m.fromSq none).set m.toSq (some ⟨.black, k'⟩))
        (put : allowed right a.white b m.toSq (some ⟨.black, k'⟩) = true)
        (b_ne : b ≠ a.white)
        (same : ∀ s, s ≠ m.fromSq → p.board s = some ⟨.black, .king⟩ → s = b)
        (b_at : ((p.board.set m.fromSq none).set m.toSq (some ⟨.black, k'⟩)) b =
          some ⟨.black, .king⟩) : ∃ b, b ≠ a.white ∧
          (∀ s, allowed right a.white b s ((applyMove p m).board s) = true) ∧
          (applyMove p m).board a.white = some ⟨.white, .king⟩ ∧
          (applyMove p m).board b = some ⟨.black, .king⟩ := by
      refine ⟨b, b_ne, fun s => ?_, ?_, by rw [board]; exact b_at⟩
      · rw [board]
        refine allowed_set h.rest (fun s f _ ok => ?_) put s
        cases hq : p.board s with
        | none => rfl
        | some q =>
          rw [hq] at ok
          obtain ⟨c, k⟩ := q
          cases c <;> cases k <;> simp only [allowed] at ok ⊢ <;> first
            | exact ok
            | exact decide_eq_true (same s f hq)
      · rw [board, Board.set_ne _ _ to_w, Board.set_ne _ _ w_from, h.white]
    have other (nk : k ≠ .king) : ∀ s, s ≠ m.fromSq → p.board s = some ⟨.black, .king⟩ →
        s = a.black := by
      intro s _ hs'
      have := h.rest s; rw [hs'] at this; exact of_decide_eq_true this
    have b_from (nk : k ≠ .king) : a.black ≠ m.fromSq := by
      intro e; rw [← e, h.black] at hs; cases hs; exact nk rfl
    have stay (nk : k ≠ .king) (k' : PieceKind) :
        ((p.board.set m.fromSq none).set m.toSq (some ⟨.black, k'⟩)) a.black =
          some ⟨.black, .king⟩ := by
      rw [Board.set_ne _ _ to_b, Board.set_ne _ _ (b_from nk), h.black]
    cases k with
    | king =>
      have src : m.fromSq = a.black := of_decide_eq_true ok
      rcases (pseudo_king_iff hs turn.symm rfl).mp leg.1 with ⟨prom, dst, -⟩ | castle
      · have d := mem_kingSquares.mp dst
        refine finish m.toSq .king ?_ (by simp [allowed]) to_w.symm (fun s f hs' => ?_)
          (Board.set_same ..)
        · have := applyBoard_normal hs (by rintro ⟨-, x⟩; omega) (by simp)
          rw [prom] at this; exact this
        · have := h.rest s; rw [hs'] at this
          exact (f (src ▸ of_decide_eq_true this)).elim
      · exact (no_castle h m castle).elim
    | bishop =>
      obtain ⟨prom, att⟩ := from_.2
      have diag := att.2.1
      have b := applyBoard_normal hs (by simp) (by simp)
      rw [prom] at b
      refine finish a.black .bishop b ?_ apart.symm (other (by simp)) (stay (by simp) _)
      simp only [allowed, Bool.or_eq_true, decide_eq_true_eq] at ok ⊢
      rcases ok with ok | ok
      · left
        simp only [Square.fileDiff, Square.rankDiff, tint] at diag ok ⊢
        omega
      · exact (officer ok (by simp)).elim
    | queen | rook | knight => exact (officer (of_decide_eq_true ok) (by simp)).elim
    | pawn =>
      simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨-, promo, shape⟩ := from_.2
      rw [turn] at promo shape
      have straight : m.toSq.file = m.fromSq.file := by
        have f (x : Square.fileDiff m.fromSq m.toSq = 0) : m.toSq.file = m.fromSq.file := by
          simp only [Square.fileDiff] at x; exact Fin.ext (by omega)
        rcases shape with s | s | s | s
        · exact f s.1
        · exact f s.1
        · rw [open_] at s; exact s.2.2.elim
        · -- En passant needs a white pawn.
          have cap := s.2.2.2.2.2.1
          rw [turn] at cap
          have := h.rest ⟨m.toSq.file, m.fromSq.rank⟩
          rw [cap] at this; cases this
      have level : (Square.fileDiff m.fromSq m.toSq).natAbs ≠ 1 := by
        simp only [Square.fileDiff, straight]; omega
      have b := applyBoard_normal hs (by simp) (fun x => level x.2.1)
      by_cases last : m.toSq.rank = pawnPromoRank .black
      · have there : m.toSq = corner right := by
          have : m.toSq = ⟨m.toSq.file, m.toSq.rank⟩ := rfl
          rw [this, straight, ok.1, last]; rfl
        cases prom : m.promotion with
        | none => rw [prom] at promo; have := promo.mp last; cases this
        | some pk =>
          rw [prom] at b
          refine finish a.black pk.toPieceKind b ?_ apart.symm (other (by simp)) (stay (by simp) _)
          cases pk <;> simp [PromotionPiece.toPieceKind, allowed, there]
      · have prom : m.promotion = none := by
          cases prom : m.promotion with
          | none => rfl
          | some _ => rw [prom] at promo; exact (last (promo.mpr rfl)).elim
        rw [prom] at b
        refine finish a.black .pawn b ?_ apart.symm (other (by simp)) (stay (by simp) _)
        simp only [allowed, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨straight.trans ok.1, fun z => last (Fin.ext ?_)⟩
        rw [z]; rfl

/-! ## The harder game -/

def play (right : Bool) (p : Position) : Move :=
  choose p fun m => (encode right (applyMove p m)).any (safe right)

theorem safe_iff : safe right a = true ↔
    (a.white = corner right ∨ near a.white (corner right) = true) ∧ a.white ≠ a.black ∧
      near a.white a.black = false ∧ (a.turn = .white ∨ a.prize = false) := by
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    and_assoc]

/-- White always has a step that keeps the defense, if any move is legal. -/
theorem answer (h : Fits right p a) (ok : safe right a = true) (turn : p.sideToMove = .white)
    (can : HasLegalMove p) :
    ∃ m, IsLegalMove p m ∧ (encode right (applyMove p m)).any (safe right) = true := by
  obtain ⟨zone, apart, far, -⟩ := safe_iff.mp ok
  have good {t : Square} (n : near a.white t = true) (off : t ≠ a.black)
      (leg : IsLegalMove p ⟨a.white, t, none⟩)
      (z : t = corner right ∨ near t (corner right) = true)
      (free : taken ((applyMove p ⟨a.white, t, none⟩).board (corner right)) = false) :
      (encode right (applyMove p ⟨a.white, t, none⟩)).any (safe right) = true := by
    rw [encode_iff.mpr (step_fits h turn n off apart)]
    exact safe_iff.mpr ⟨z, off, step_apart h turn n off apart leg, .inr free⟩
  rcases zone with home | n
  · obtain ⟨m, leg⟩ := can
    obtain ⟨eq, n, target⟩ := white_moves h turn leg
    have off : m.toSq ≠ a.black := by
      intro e
      have := targetOK_iff.mp target
      rw [e, h.black] at this; exact this.2 rfl
    rw [eq] at leg
    refine ⟨_, leg, good n off leg (.inr (by rw [near_comm, ← home]; exact n)) ?_⟩
    have moved : corner right ≠ m.toSq := by
      rw [← home]; intro e; simp [near, ← e] at n
    rw [step_board h n, Board.set_ne _ _ moved, ← home, Board.set_same]; rfl
  · have leg := corner_legal h turn n apart far
    refine ⟨_, leg, good n (corner_clique right _ _ n apart far).1.symm leg (.inl rfl) ?_⟩
    rw [step_board h n, Board.set_same]; rfl

def model (right : Bool) : Harder .white State where
  encode := encode right
  turn := State.turn
  safe := safe right
  attacks := attacks
  ready := fun _ => true
  play := play right
  turn_eq h := (encode_iff.mp h).turn
  not_mated := by
    intro p a enc ok turn mate
    have h := encode_iff.mp enc
    obtain ⟨zone, apart, far, -⟩ := safe_iff.mp ok
    rcases zone with home | n
    · obtain ⟨k, hk, att⟩ := mate.1
      rw [turn] at hk att
      have : k = corner right := by
        have := h.rest k; rw [hk] at this; rw [← home]; exact of_decide_eq_true this
      subst this
      refine corner_quiet h.rest ?_ att
      rw [near_comm, ← home]; exact far
    · exact mate.2 ⟨_, corner_legal h turn n apart far⟩
  covers := by
    intro p a m enc ok turn leg
    have h := encode_iff.mp enc
    have black : p.sideToMove = .black := by cases e : p.sideToMove <;> simp_all
    obtain ⟨-, -, -, np⟩ := safe_iff.mp ok
    have np : a.prize = false := np.resolve_left (by rw [h.turn, black]; decide)
    obtain ⟨b, ne, rest, w_at, b_at⟩ := black_moves h black np leg
    have fit : Fits right (applyMove p m)
        ⟨a.white, b, .white, taken ((applyMove p m).board (corner right))⟩ :=
      ⟨w_at, b_at, rest, by simp [applyMove, black, Color.opponent], rfl⟩
    refine ⟨_, encode_iff.mpr fit, rfl, rfl, ne.symm, ?_⟩
    -- Black may not stand next to White's king.
    apply Bool.eq_false_iff.mpr
    intro close
    refine leg.2 ⟨b, by rw [black]; exact b_at, a.white, ?_⟩
    rw [w_at, black]
    exact ⟨rfl, king_attacks.mpr close⟩
  holds := by
    rintro a a' ok - ⟨w, t, ne, far⟩
    obtain ⟨zone, -⟩ := safe_iff.mp ok
    exact safe_iff.mpr ⟨by rw [w]; exact zone, by rw [w]; exact ne, by rw [w]; exact far, .inl t⟩
  mobile := fun _ _ _ _ => rfl
  replies := by
    intro p a enc ok turn _ can
    obtain ⟨leg, next⟩ := choose_spec (answer (encode_iff.mp enc) ok turn can)
    refine ⟨leg, ?_⟩
    cases e : encode right (applyMove p (play right p)) with
    | none => rw [play] at e; rw [e] at next; cases next
    | some a' => rw [play] at e; rw [e] at next; exact ⟨a', rfl, next⟩

/-- **White never loses with a king on or beside the corner**, whatever the
    number of wrong bishops and pawns on the file. -/
theorem holds (right : Bool) (s : GameState) (h : (model right).inside s.position = true) :
    ForcesAtLeastDraw .white (fun t => .move (play right t.position)) s :=
  (model right).defends s h

/-- This reads the states alone. Reading them through `model` would bring in
    its proofs, and an executable strategy must not depend on choice. -/
def bound (right : Bool) : Upper := fun p =>
  bif (encode right p).any (safe right) then 0 else 150

theorem bound_ok (right : Bool) (p : Position) : UpperOK noKeys .black (bound right) p :=
  (model right).bound_ok p

theorem bound_respects (right : Bool) : Respects (bound right) := by
  intro p q eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  have turn : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [bound, encode, find, board, turn]

/-- Both corners beside the lone-king rule, as one exit for searches. -/
def exit : Upper := fun p => min (loneKing .black p) (min (bound false p) (bound true p))

theorem exit_ok (p : Position) : UpperOK noKeys .black exit p :=
  upperOK_min (loneKing_ok _ .black) (upperOK_min (bound_ok false) (bound_ok true)) p

theorem exit_respects : Respects exit := fun p q eq => by
  simp only [exit, loneKing_respects .black p q eq, bound_respects false p q eq,
    bound_respects true p q eq]

/-- info: 'SolveChess.WrongBishop.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holds
/-- info: 'SolveChess.WrongBishop.exit' depends on axioms: [propext] -/
#guard_msgs in #print axioms exit
/-- info: 'SolveChess.WrongBishop.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms play

end SolveChess.WrongBishop
