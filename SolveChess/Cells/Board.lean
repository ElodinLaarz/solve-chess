import SolveChess.Cells.Bits

/-! # A fixed background with two kings that move

The background `S` holds every piece except the kings. `place S K` adds
the kings. The results below describe checks and legal moves on every
such board through sets of king placements. A king can block a line, so
the squares between an attacker and its target matter.
-/

namespace SolveChess.Cells

open Fast

def place (S : Board) (K : Kings) : Board :=
  (S.set (K .white) (some ⟨.white, .king⟩)).set (K .black) (some ⟨.black, .king⟩)

def NoKing (S : Board) : Prop := ∀ s p, S s = some p → p.kind ≠ .king

/-- The kings stand on two different empty squares of the background. -/
structure Fits (S : Board) (K : Kings) : Prop where
  empty : ∀ c, S (K c) = none
  apart : K .white ≠ K .black

theorem Fits.ne {S : Board} {K : Kings} (h : Fits S K) (c : Color) : K c ≠ K c.opponent := by
  cases c
  · exact h.apart
  · exact h.apart.symm

theorem place_king {S : Board} {K : Kings} (h : K .white ≠ K .black) (c : Color) :
    place S K (K c) = some ⟨c, .king⟩ := by
  cases c
  · rw [place, Board.set_ne _ _ h, Board.set_same]
  · rw [place, Board.set_same]

theorem place_off {S : Board} {K : Kings} {s : Square} (h : ∀ c, K c ≠ s) :
    place S K s = S s := by
  rw [place, Board.set_ne _ _ (h .black).symm, Board.set_ne _ _ (h .white).symm]

/-- A square holds a king or shows the background. -/
theorem place_cases {S : Board} {K : Kings} (h : K .white ≠ K .black) (s : Square) :
    (∃ c, K c = s ∧ place S K s = some ⟨c, .king⟩) ∨ ((∀ c, K c ≠ s) ∧ place S K s = S s) := by
  by_cases on : ∃ c, K c = s
  · obtain ⟨c, rfl⟩ := on
    exact .inl ⟨c, rfl, place_king h c⟩
  · have off : ∀ c, K c ≠ s := fun c e => on ⟨c, e⟩
    exact .inr ⟨off, place_off off⟩

theorem place_none {S : Board} {K : Kings} (h : K .white ≠ K .black) (s : Square) :
    place S K s = none ↔ S s = none ∧ ∀ c, K c ≠ s := by
  rcases place_cases (S := S) h s with ⟨c, e, v⟩ | ⟨off, v⟩
  · rw [v]
    constructor
    · intro no; cases no
    · intro ok; exact (ok.2 c e).elim
  · rw [v]
    constructor
    · intro no; exact ⟨no, off⟩
    · intro ok; exact ok.1

theorem Fits.off {S : Board} {K : Kings} (h : Fits S K) {s : Square} (hs : S s ≠ none) (c : Color) :
    K c ≠ s := fun e => hs (e ▸ h.empty c)

theorem place_set {S : Board} {K : Kings} {s : Square} (h : ∀ c, K c ≠ s) (v : Option Piece) :
    (place S K).set s v = place (S.set s v) K := by
  apply Board.ext
  intro x
  have w := (h .white).symm
  have b := (h .black).symm
  simp only [place, Board.set]
  by_cases e : x = s
  · subst e; simp [w, b]
  · simp [e]

/-! ## Attacks -/

/-- The shape of an attack, before asking what stands in the way. -/
def shape (p : Piece) (s t : Square) : Bool :=
  let df := (Square.fileDiff s t).natAbs
  let dr := (Square.rankDiff s t).natAbs
  match p.kind with
  | .king => decide (s ≠ t) && decide (df ≤ 1) && decide (dr ≤ 1)
  | .knight => (df == 1 && dr == 2) || (df == 2 && dr == 1)
  | .rook => orthoLine s t
  | .bishop => diagLine s t
  | .queen => orthoLine s t || diagLine s t
  | .pawn => df == 1 && decide (Square.rankDiff s t = pawnDir p.color)

/-- The squares a blocker could use. -/
def way (k : PieceKind) (s t : Square) : List Square :=
  match k with
  | .rook | .bishop | .queen => betweenN s t
  | _ => []

theorem attacks_iff (B : Board) (p : Piece) (s t : Square) :
    PieceAttacks B p s t ↔ shape p s t = true ∧ ∀ x ∈ way p.kind s t, B x = none := by
  unfold PieceAttacks shape way
  cases hk : p.kind <;> simp only [pathClear_iff, between_eq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, orthoLine_iff, diagLine_iff, beq_iff_eq, List.not_mem_nil, false_implies,
    implies_true, and_true, ne_eq]
  all_goals grind [Square.fileDiff, Square.rankDiff]

/-! ## Checks -/

/-- An attacker never blocks its own line and neither does its target. -/
theorem target_free : ∀ k : PieceKind, ∀ s t : Square,
    (orthoLine s t || diagLine s t) = true → t ∉ way k s t := by
  have h : (Square.all.all fun s => Square.all.all fun t =>
      !(orthoLine s t || diagLine s t) || !elemSq t (betweenN s t)) = true := by decide +kernel
  intro k s t line mem
  have := List.all_eq_true.mp (List.all_eq_true.mp h s (Square.mem_all s)) t (Square.mem_all t)
  rw [line] at this
  have hit : elemSq t (betweenN s t) = true := by
    rw [elemSq_iff]
    cases k <;> simp [way] at mem <;> exact mem
  simp [hit] at this

theorem target_out {p : Piece} {s t : Square} (h : shape p s t = true) : t ∉ way p.kind s t := by
  cases hk : p.kind <;> simp only [shape, hk] at h <;>
    first
    | (simp [way]; done)
    | exact target_free _ _ _ (by simp [h])

/-- All background squares that hold a piece. -/
def men (S : Board) : List Square := Square.all.filter fun s => (S s).isSome

theorem mem_men {S : Board} {s : Square} : s ∈ men S ↔ S s ≠ none := by
  simp [men, Square.mem_all, Option.isSome_iff_ne_none]

/-- Squares worth testing as targets of an attack from `s`. -/
def aims (p : Piece) (s : Square) : List Square :=
  match p.kind with
  | .pawn => pawnDests p.color s
  | .knight => knightSquares s
  | .king => kingSquares s
  | _ => Square.all

/-- The squares `p` could attack from `s` if both kings stood aside. -/
def hits (S : Board) (p : Piece) (s : Square) : List Square :=
  (aims p s).filter fun t => shape p s t && (way p.kind s t).all fun x => (S x).isNone

/-- The pairs in which `p` on `s` attacks the king of color `c`. The other
    king blocks a line when it stands on the way. -/
def rays (S : Board) (c : Color) (p : Piece) (s : Square) : List Square → Nat
  | [] => 0
  | t :: l => diff (at_ c t) (on c.opponent (way p.kind s t)) ||| rays S c p s l

/-- The pairs in which the king of color `c` stands in check. -/
def checked (S : Board) (c : Color) (l : List Square) : Nat :=
  l.foldr (fun s X => match S s with
    | some p => bif p.color == c.opponent then rays S c p s (hits S p s) ||| X else X
    | none => X) adjacent

theorem aims_cover {p : Piece} {s t : Square} (h : shape p s t = true) : t ∈ aims p s := by
  cases hk : p.kind <;> simp only [shape, aims, hk] at h ⊢ <;> try exact Square.mem_all t
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact mem_kingSquares.mpr ⟨h.1.1, h.1.2, h.2⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    refine mem_knightSquares.mpr ⟨?_, h⟩
    rintro rfl
    simp only [Square.fileDiff, Square.rankDiff] at h
    omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact mem_pawnDests (.inr (.inr h))

theorem mem_hits {S : Board} {p : Piece} {s t : Square} :
    t ∈ hits S p s ↔ shape p s t = true ∧ ∀ x ∈ way p.kind s t, S x = none := by
  simp only [hits, List.mem_filter, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none]
  exact ⟨fun h => h.2, fun h => ⟨aims_cover h.1, h⟩⟩

theorem mem_rays (S : Board) (c : Color) (p : Piece) (s : Square) (l : List Square) (K : Kings) :
    mem (rays S c p s l) K = true ↔ K c ∈ l ∧ K c.opponent ∉ way p.kind s (K c) := by
  induction l with
  | nil => simp [rays]
  | cons t l ih =>
    simp only [rays, mem_or, mem_diff, mem_at, mem_on, Bool.or_eq_true, ih, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
      · exact ⟨.inl rfl, h⟩
      · exact ⟨.inr h, h'⟩
    · rintro ⟨rfl | h, h'⟩
      · exact .inl ⟨rfl, h'⟩
      · exact .inr ⟨h, h'⟩

/-- An attack on the king, with the kings as the only variable blockers. -/
theorem attack_place {S : Board} {K : Kings} (fit : Fits S K) (c : Color) (p : Piece) (s : Square) :
    PieceAttacks (place S K) p s (K c) ↔
      K c ∈ hits S p s ∧ K c.opponent ∉ way p.kind s (K c) := by
  rw [attacks_iff, mem_hits]
  constructor
  · rintro ⟨sh, clear⟩
    refine ⟨⟨sh, fun x hx => ((place_none fit.apart x).mp (clear x hx)).1⟩, fun on => ?_⟩
    exact ((place_none fit.apart _).mp (clear _ on)).2 _ rfl
  · rintro ⟨⟨sh, clear⟩, off⟩
    refine ⟨sh, fun x hx => (place_none fit.apart x).mpr ⟨clear x hx, fun d e => ?_⟩⟩
    subst e
    by_cases same : d = c
    · subst same; exact target_out sh hx
    · have : d = c.opponent := by cases d <;> cases c <;> simp_all [Color.opponent]
      subst this; exact off hx

theorem mem_checked_list {S : Board} (c : Color) (l : List Square) (K : Kings) :
    mem (checked S c l) K = true ↔ (K c = K c.opponent ∨ Near (K c) (K c.opponent)) ∨
      ∃ s ∈ l, ∃ p, S s = some p ∧ p.color = c.opponent ∧
        K c ∈ hits S p s ∧ K c.opponent ∉ way p.kind s (K c) := by
  induction l with
  | nil => simp [checked, mem_adjacent K c]
  | cons s l ih =>
    have unfold_ : checked S c (s :: l) = (match S s with
        | some p => bif p.color == c.opponent then rays S c p s (hits S p s) ||| checked S c l
          else checked S c l
        | none => checked S c l) := rfl
    rw [unfold_]
    simp only [List.mem_cons, exists_eq_or_imp]
    cases hs : S s with
    | none => simp only [ih]; simp
    | some p =>
      by_cases col : p.color = c.opponent
      · simp only [col, beq_self_eq_true, cond_true, mem_or, Bool.or_eq_true, mem_rays, ih,
          Option.some.injEq, exists_eq_left', true_and]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
      · have : (p.color == c.opponent) = false := by simp [col]
        simp only [this, cond_false, ih, Option.some.injEq, exists_eq_left', col, false_and,
          false_or]

/-- A pair outside the checked set keeps the kings on different squares. -/
theorem checked_apart {S : Board} {c : Color} {l : List Square} {K : Kings}
    (h : mem (checked S c l) K = false) : K c ≠ K c.opponent := by
  intro e
  have := (mem_checked_list (S := S) c l K).mpr (.inl (.inl e))
  rw [h] at this; cases this

/-- **Check, for every pair of kings at once.** -/
theorem mem_checked {S : Board} (nk : NoKing S) {K : Kings} (fit : Fits S K) (c : Color) :
    mem (checked S c (men S)) K = true ↔ InCheck (place S K) c := by
  rw [mem_checked_list]
  constructor
  · intro h
    refine ⟨K c, place_king fit.apart c, ?_⟩
    rcases h with (same | near) | ⟨s, -, p, hs, col, hit⟩
    · exact (fit.ne c same).elim
    · refine ⟨K c.opponent, ?_⟩
      rw [place_king fit.apart]
      exact ⟨rfl, near.symm⟩
    · refine ⟨s, ?_⟩
      rw [place_off (fit.off (by simp [hs])), hs]
      exact ⟨col, (attack_place fit c p s).mpr hit⟩
  · rintro ⟨k, hk, s, att⟩
    have : k = K c := by
      rcases place_cases (S := S) fit.apart k with ⟨d, e, v⟩ | ⟨-, v⟩
      · rw [v] at hk; cases hk; exact e.symm
      · rw [v] at hk; exact (nk _ _ hk rfl).elim
    subst this
    rcases place_cases (S := S) fit.apart s with ⟨d, e, v⟩ | ⟨-, v⟩
    · rw [v] at att
      obtain ⟨col, h⟩ := att
      subst e
      simp only at col
      subst col
      exact .inl (.inr (Near.symm h))
    · rw [v] at att
      cases hs : S s with
      | none => simp [hs] at att
      | some p =>
        simp only [hs] at att
        exact .inr ⟨s, mem_men.mpr (by simp [hs]), p, hs, att.1, (attack_place fit c p s).mp att.2⟩

end SolveChess.Cells
