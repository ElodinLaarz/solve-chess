import SolveChess.Rules

/-!
# A faster legal move generator, proved against `IsLegalMove`

`legalMoves` tries all 64 destinations for every piece and decides
`IsLegalMove` for each. `fastLegalMoves` lists only the squares a piece can
reach by its geometry and keeps the legal ones.

Facts about lines on the empty board do not mention a position, so the
kernel checks them by enumerating squares.
-/

namespace SolveChess
namespace Fast

/-! ## Squares reached by an offset -/

/-- The square with file `f - 2` and rank `r - 2`, if it is on the board.
    The bias of two keeps every offset used below a natural number. -/
def mk? (f r : Nat) : Option Square :=
  if h : (Nat.ble 2 f && Nat.ble f 9 && Nat.ble 2 r && Nat.ble r 9) = true then
    some ⟨⟨f - 2, by simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega⟩,
      ⟨r - 2, by simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega⟩⟩
  else none

theorem mk?_eq_some {f r : Nat} {sq : Square} :
    mk? f r = some sq ↔ f = sq.file.val + 2 ∧ r = sq.rank.val + 2 := by
  rcases sq with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold mk?
  split
  · next h =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    simp only [Option.some.injEq, Square.mk.injEq, Fin.mk.injEq]
    omega
  · next h =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    simp only [reduceCtorEq, false_iff]
    omega

/-- The square `d.1 - 2` files and `d.2 - 2` ranks away from `sq`. -/
def shift (sq : Square) (d : Nat × Nat) : Option Square :=
  mk? (sq.file.val + d.1) (sq.rank.val + d.2)

theorem shift_eq_some {a b : Square} {d : Nat × Nat} :
    shift a d = some b ↔
      a.file.val + d.1 = b.file.val + 2 ∧ a.rank.val + d.2 = b.rank.val + 2 :=
  mk?_eq_some

def kingSteps : List (Nat × Nat) :=
  [(1, 1), (1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2), (3, 3)]

def knightSteps : List (Nat × Nat) :=
  [(0, 1), (0, 3), (1, 0), (1, 4), (3, 0), (3, 4), (4, 1), (4, 3)]

/-- Rook directions, each coordinate biased by two. -/
def orthoDirs : List (Nat × Nat) := [(3, 2), (1, 2), (2, 3), (2, 1)]

/-- Bishop directions, each coordinate biased by two. -/
def diagDirs : List (Nat × Nat) := [(3, 3), (3, 1), (1, 3), (1, 1)]

def kingSquares (sq : Square) : List Square := kingSteps.filterMap (shift sq)

def knightSquares (sq : Square) : List Square := knightSteps.filterMap (shift sq)

/-- Walk from biased coordinates `f`, `r` in direction `d` until the edge. -/
def rayGo (d : Nat × Nat) : Nat → Nat → Nat → List Square
  | 0, _, _ => []
  | n + 1, f, r =>
    match mk? (f + d.1 - 2) (r + d.2 - 2) with
    | some sq => sq :: rayGo d n (f + d.1 - 2) (r + d.2 - 2)
    | none => []

/-- The squares from `sq` to the edge in direction `d`, nearest first. -/
def ray (sq : Square) (d : Nat × Nat) : List Square :=
  rayGo d 7 (sq.file.val + 2) (sq.rank.val + 2)

/-- Biased rank offset of one pawn step. -/
def fwd : Color → Nat
  | .white => 3
  | .black => 1

/-- Biased rank offset of a double pawn step. -/
def fwd2 : Color → Nat
  | .white => 4
  | .black => 0

/-- Destinations of pushes and captures by a pawn of color `c`. -/
def pawnDests (c : Color) (sq : Square) : List Square :=
  [(2, fwd c), (2, fwd2 c), (1, fwd c), (3, fwd c)].filterMap (shift sq)

/-- Squares from which a pawn of color `c` attacks `target`. -/
def pawnSources (c : Color) (target : Square) : List Square :=
  [(1, fwd c.opponent), (3, fwd c.opponent)].filterMap (shift target)

def castleDests (src : Square) : List Square :=
  if src = Square.e1 then [Square.g1, Square.c1]
  else if src = Square.e8 then [Square.g8, Square.c8]
  else []

/-! ## Steps of kings, knights and pawns -/

theorem square_ne_iff {a b : Square} :
    a ≠ b ↔ a.file.val ≠ b.file.val ∨ a.rank.val ≠ b.rank.val := by
  rcases a with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases b with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  simp only [ne_eq, Square.mk.injEq, Fin.mk.injEq]
  omega

theorem mem_kingSquares {a b : Square} :
    b ∈ kingSquares a ↔
      a ≠ b ∧ (Square.fileDiff a b).natAbs ≤ 1 ∧ (Square.rankDiff a b).natAbs ≤ 1 := by
  simp only [kingSquares, kingSteps, List.mem_filterMap, shift_eq_some, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, square_ne_iff,
    Square.fileDiff, Square.rankDiff]
  omega

theorem mem_knightSquares {a b : Square} :
    b ∈ knightSquares a ↔
      a ≠ b ∧ (((Square.fileDiff a b).natAbs = 1 ∧ (Square.rankDiff a b).natAbs = 2) ∨
        ((Square.fileDiff a b).natAbs = 2 ∧ (Square.rankDiff a b).natAbs = 1)) := by
  simp only [knightSquares, knightSteps, List.mem_filterMap, shift_eq_some, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, square_ne_iff,
    Square.fileDiff, Square.rankDiff]
  omega

/-- King steps are symmetric, so an attacking king is found from its target. -/
theorem mem_kingSquares' {a b : Square} :
    a ∈ kingSquares b ↔
      a ≠ b ∧ (Square.fileDiff a b).natAbs ≤ 1 ∧ (Square.rankDiff a b).natAbs ≤ 1 := by
  simp only [kingSquares, kingSteps, List.mem_filterMap, shift_eq_some, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, square_ne_iff,
    Square.fileDiff, Square.rankDiff]
  omega

/-- Knight steps are symmetric, so an attacking knight is found from its target. -/
theorem mem_knightSquares' {a b : Square} :
    a ∈ knightSquares b ↔
      a ≠ b ∧ (((Square.fileDiff a b).natAbs = 1 ∧ (Square.rankDiff a b).natAbs = 2) ∨
        ((Square.fileDiff a b).natAbs = 2 ∧ (Square.rankDiff a b).natAbs = 1)) := by
  simp only [knightSquares, knightSteps, List.mem_filterMap, shift_eq_some, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, square_ne_iff,
    Square.fileDiff, Square.rankDiff]
  omega

theorem mem_pawnSources {c : Color} {a b : Square} :
    a ∈ pawnSources c b ↔
      a ≠ b ∧ (Square.fileDiff a b).natAbs = 1 ∧ Square.rankDiff a b = pawnDir c := by
  cases c <;>
  · simp only [pawnSources, fwd, Color.opponent, pawnDir, List.mem_filterMap, shift_eq_some,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      square_ne_iff, Square.fileDiff, Square.rankDiff]
    omega

theorem mem_pawnDests {c : Color} {a b : Square}
    (h : (Square.fileDiff a b = 0 ∧ Square.rankDiff a b = pawnDir c) ∨
      (Square.fileDiff a b = 0 ∧ Square.rankDiff a b = 2 * pawnDir c) ∨
      ((Square.fileDiff a b).natAbs = 1 ∧ Square.rankDiff a b = pawnDir c)) :
    b ∈ pawnDests c a := by
  revert h
  cases c <;>
  · simp only [pawnDests, fwd, fwd2, pawnDir, List.mem_filterMap, shift_eq_some,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Square.fileDiff, Square.rankDiff]
    omega

/-! ## The squares that `PathClear` inspects -/

/-- The squares strictly between `a` and `b` in the sense of `PathClear`. -/
def between (a b : Square) : List Square :=
  (List.range (max (Square.fileDiff a b).natAbs (Square.rankDiff a b).natAbs)).filterMap
    fun k => if 1 ≤ k then raySquare? a b k else none

theorem pathClear_iff (board : Board) (a b : Square) :
    PathClear board a b ↔ ∀ sq ∈ between a b, board sq = none := by
  unfold PathClear between
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro h sq ⟨k, hk, hsq⟩
    split at hsq
    · next h1 =>
      have := h ⟨k, hk⟩ h1
      rw [hsq] at this
      exact this
    · contradiction
  · intro h k hk
    cases hsq : raySquare? a b k.val with
    | none => trivial
    | some sq => exact h sq ⟨k.val, k.isLt, by simp [hk, hsq]⟩

/-- Biased direction from coordinate `x` to coordinate `y`. -/
def sgn (x y : Nat) : Nat := if x < y then 3 else if y < x then 1 else 2

theorem ofInt?_eq_some {f r : Int} {sq : Square} :
    Square.ofInt? f r = some sq ↔ f = sq.file.val ∧ r = sq.rank.val := by
  rcases sq with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold Square.ofInt?
  split
  · split
    · simp only [Option.some.injEq, Square.mk.injEq, Fin.mk.injEq]
      omega
    · simp only [reduceCtorEq, false_iff]
      omega
  · simp only [reduceCtorEq, false_iff]
    omega

/-- `raySquare?` without integers, which the kernel evaluates much faster. -/
theorem raySquare?_eq (a b : Square) (k : Nat) :
    raySquare? a b k = mk? (a.file.val + 2 + k * sgn a.file.val b.file.val - 2 * k)
      (a.rank.val + 2 + k * sgn a.rank.val b.rank.val - 2 * k) := by
  apply Option.ext
  intro sq
  simp only [raySquare?, ofInt?_eq_some, mk?_eq_some, stepSign, sgn, Square.fileDiff,
    Square.rankDiff]
  repeat' split
  all_goals omega

/-- `between` without integers. -/
def betweenN (a b : Square) : List Square :=
  (List.range (max (a.file.val - b.file.val + (b.file.val - a.file.val))
    (a.rank.val - b.rank.val + (b.rank.val - a.rank.val)))).filterMap
    fun k => if 1 ≤ k then
      mk? (a.file.val + 2 + k * sgn a.file.val b.file.val - 2 * k)
        (a.rank.val + 2 + k * sgn a.rank.val b.rank.val - 2 * k)
      else none

theorem between_eq (a b : Square) : between a b = betweenN a b := by
  unfold between betweenN
  have h : max (Square.fileDiff a b).natAbs (Square.rankDiff a b).natAbs =
      max (a.file.val - b.file.val + (b.file.val - a.file.val))
        (a.rank.val - b.rank.val + (b.rank.val - a.rank.val)) := by
    simp only [Square.fileDiff, Square.rankDiff]
    omega
  rw [h]
  simp only [raySquare?_eq]

/-! ## Lines on the empty board, checked by enumeration

The checks are Boolean functions so that the kernel evaluates them without
building proof terms. -/

theorem beq_true_iff {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simpa using Nat.ne_of_beq_eq_false h
  · simpa using Nat.eq_of_beq_eq_true h

def sqEq (a b : Square) : Bool :=
  Nat.beq a.file.val b.file.val && Nat.beq a.rank.val b.rank.val

theorem sqEq_iff {a b : Square} : sqEq a b = true ↔ a = b := by
  rcases a with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases b with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  simp [sqEq]

def listEq : List Square → List Square → Bool
  | [], [] => true
  | a :: as, b :: bs => sqEq a b && listEq as bs
  | _, _ => false

theorem listEq_iff {l₁ l₂ : List Square} : listEq l₁ l₂ = true ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [listEq]
  | cons a as ih => cases l₂ <;> simp [listEq, sqEq_iff, ih]

def elemSq (x : Square) : List Square → Bool
  | [] => false
  | y :: ys => sqEq x y || elemSq x ys

theorem elemSq_iff {x : Square} {l : List Square} : elemSq x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [elemSq]
  | cons y ys ih => simp [elemSq, sqEq_iff, ih]

/-- Distinct squares on a common file or rank. -/
def orthoLine (t x : Square) : Bool :=
  (!Nat.beq t.file.val x.file.val || !Nat.beq t.rank.val x.rank.val) &&
    (Nat.beq t.file.val x.file.val || Nat.beq t.rank.val x.rank.val)

/-- Distinct squares on a common diagonal. -/
def diagLine (t x : Square) : Bool :=
  !Nat.beq t.file.val x.file.val &&
    Nat.beq (t.file.val - x.file.val + (x.file.val - t.file.val))
      (t.rank.val - x.rank.val + (x.rank.val - t.rank.val))

theorem orthoLine_iff {t x : Square} : orthoLine t x = true ↔
    t ≠ x ∧ (Square.fileDiff t x = 0 ∨ Square.rankDiff t x = 0) := by
  simp only [orthoLine, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_true_iff,
    beq_false_iff, square_ne_iff, Square.fileDiff, Square.rankDiff]
  omega

theorem orthoLine_iff' {t x : Square} : orthoLine t x = true ↔
    x ≠ t ∧ (Square.fileDiff x t = 0 ∨ Square.rankDiff x t = 0) := by
  simp only [orthoLine, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_true_iff,
    beq_false_iff, square_ne_iff, Square.fileDiff, Square.rankDiff]
  omega

theorem diagLine_iff {t x : Square} : diagLine t x = true ↔
    t ≠ x ∧ (Square.fileDiff t x).natAbs = (Square.rankDiff t x).natAbs := by
  simp only [diagLine, Bool.and_eq_true, Bool.not_eq_true', beq_true_iff,
    beq_false_iff, square_ne_iff, Square.fileDiff, Square.rankDiff]
  omega

theorem diagLine_iff' {t x : Square} : diagLine t x = true ↔
    x ≠ t ∧ (Square.fileDiff x t).natAbs = (Square.rankDiff x t).natAbs := by
  simp only [diagLine, Bool.and_eq_true, Bool.not_eq_true', beq_true_iff,
    beq_false_iff, square_ne_iff, Square.fileDiff, Square.rankDiff]
  omega

/-- Walk a ray from `t`. `rev` holds the squares already passed, nearest last.
    Each square must lie on the given kind of line, with exactly the passed
    squares between it and `t`. -/
def rayOK (line : Square → Square → Bool) (t : Square) : List Square → List Square → Bool
  | _, [] => true
  | rev, x :: rest =>
    line t x && listEq (betweenN t x) rev.reverse && listEq (betweenN x t) rev &&
      rayOK line t (x :: rev) rest

theorem rayOK_split {line : Square → Square → Bool} {t : Square} {l rev : List Square}
    (h : rayOK line t rev l = true) {pre post : List Square} {x : Square}
    (hl : l = pre ++ x :: post) :
    line t x = true ∧ between t x = rev.reverse ++ pre ∧ between x t = pre.reverse ++ rev := by
  induction l generalizing rev pre with
  | nil => simp at hl
  | cons y ys ih =>
    simp only [rayOK, Bool.and_eq_true, listEq_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      simp [between_eq, h1, h2, h3]
    | cons z pre' =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, hys⟩ := hl
      have := ih h4 hys
      simpa using this

def raysOK (line : Square → Square → Bool) (dirs : List (Nat × Nat)) : Bool :=
  Square.all.all fun t => dirs.all fun d => rayOK line t [] (ray t d)

/-- Every square on the given kind of line from `t` is on one of the rays. -/
def raysCover (line : Square → Square → Bool) (dirs : List (Nat × Nat)) : Bool :=
  Square.all.all fun t => Square.all.all fun x =>
    !line t x || dirs.any fun d => elemSq x (ray t d)

theorem orthoOK : raysOK orthoLine orthoDirs = true := by decide +kernel
theorem diagOK : raysOK diagLine diagDirs = true := by decide +kernel
theorem orthoCover : raysCover orthoLine orthoDirs = true := by decide +kernel
theorem diagCover : raysCover diagLine diagDirs = true := by decide +kernel

theorem ray_split {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (h : raysOK line dirs = true) {t : Square} {d : Nat × Nat} (hd : d ∈ dirs)
    {pre post : List Square} {x : Square} (hl : ray t d = pre ++ x :: post) :
    line t x = true ∧ between t x = pre ∧ between x t = pre.reverse := by
  simp only [raysOK, List.all_eq_true] at h
  simpa using rayOK_split (h t (Square.mem_all t) d hd) hl

theorem ray_cover {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (h : raysCover line dirs = true) {t x : Square} (hx : line t x = true) :
    ∃ d ∈ dirs, x ∈ ray t d := by
  simp only [raysCover, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    elemSq_iff] at h
  rcases h t (Square.mem_all t) x (Square.mem_all x) with h | h
  · rw [hx] at h; contradiction
  · exact h

/-! ## Sliding along a ray -/

/-- The squares of a ray up to and including the first occupied one. -/
def slide (board : Board) : List Square → List Square
  | [] => []
  | sq :: rest => if (board sq).isSome then [sq] else sq :: slide board rest

theorem mem_slide {board : Board} {l : List Square} {x : Square} :
    x ∈ slide board l ↔ ∃ pre post, l = pre ++ x :: post ∧ ∀ y ∈ pre, board y = none := by
  induction l with
  | nil => simp [slide]
  | cons sq rest ih =>
    unfold slide
    split
    · next hocc =>
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], rest, rfl, by simp⟩
      · rintro ⟨pre, post, hl, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          exact hl.1.symm
        | cons y pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          have := hpre y (by simp)
          rw [← hl.1] at this
          simp [this] at hocc
    · next hemp =>
      have hnone : board sq = none := by simpa using hemp
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨pre, post, rfl, hpre⟩)
        · exact ⟨[], rest, rfl, by simp⟩
        · exact ⟨sq :: pre, post, rfl, by simpa [hnone] using hpre⟩
      · rintro ⟨pre, post, hl, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          exact Or.inl hl.1.symm
        | cons y pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          exact Or.inr ⟨pre', post, hl.2, fun z hz => hpre z (by simp [hz])⟩

/-- A slider's destination with a clear path is reached by sliding along a ray. -/
theorem mem_slide_of_pathClear {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (hok : raysOK line dirs = true) (hcover : raysCover line dirs = true)
    {board : Board} {src dst : Square} (hline : line src dst = true)
    (hclear : PathClear board src dst) :
    dst ∈ dirs.flatMap fun d => slide board (ray src d) := by
  obtain ⟨d, hd, hmem⟩ := ray_cover hcover hline
  obtain ⟨pre, post, hl⟩ := List.append_of_mem hmem
  refine List.mem_flatMap.mpr ⟨d, hd, mem_slide.mpr ⟨pre, post, hl, ?_⟩⟩
  have := (ray_split hok hd hl).2.1
  rw [pathClear_iff, this] at hclear
  exact hclear

/-! ## Attacks, found by looking outward from the target -/

/-- The first piece met along a ray. -/
def firstPiece (board : Board) : List Square → Option Piece
  | [] => none
  | sq :: rest =>
    match board sq with
    | some p => some p
    | none => firstPiece board rest

theorem firstPiece_eq_some {board : Board} {l : List Square} {p : Piece} :
    firstPiece board l = some p ↔
      ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, board y = none) ∧ board x = some p := by
  induction l with
  | nil => simp [firstPiece]
  | cons sq rest ih =>
    unfold firstPiece
    cases hsq : board sq with
    | some q =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨[], sq, rest, rfl, by simp, hsq⟩
      · rintro ⟨pre, x, post, hl, hpre, hx⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          rw [← hl.1, hsq] at hx
          exact Option.some.inj hx
        | cons y pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          have := hpre y (by simp)
          rw [← hl.1, hsq] at this
          contradiction
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨pre, x, post, rfl, hpre, hx⟩
        exact ⟨sq :: pre, x, post, rfl, by simpa [hsq] using hpre, hx⟩
      · rintro ⟨pre, x, post, hl, hpre, hx⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          rw [← hl.1, hsq] at hx
          contradiction
        | cons y pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          exact ⟨pre', x, post, hl.2, fun z hz => hpre z (by simp [hz]), hx⟩

/-- A piece is first on some ray from `target` exactly when it stands on
    such a line with nothing between it and `target`. -/
theorem seen_iff {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (hok : raysOK line dirs = true) (hcover : raysCover line dirs = true)
    {board : Board} {target : Square} {p : Piece} :
    (∃ d ∈ dirs, firstPiece board (ray target d) = some p) ↔
      ∃ sq, board sq = some p ∧ line target sq = true ∧ PathClear board sq target := by
  constructor
  · rintro ⟨d, hd, hfirst⟩
    obtain ⟨pre, x, post, hl, hpre, hx⟩ := firstPiece_eq_some.mp hfirst
    obtain ⟨hline, -, hbetween⟩ := ray_split hok hd hl
    refine ⟨x, hx, hline, ?_⟩
    rw [pathClear_iff, hbetween]
    exact fun y hy => hpre y (List.mem_reverse.mp hy)
  · rintro ⟨sq, hsq, hline, hclear⟩
    obtain ⟨d, hd, hmem⟩ := ray_cover hcover hline
    obtain ⟨pre, post, hl⟩ := List.append_of_mem hmem
    refine ⟨d, hd, firstPiece_eq_some.mpr ⟨pre, sq, post, hl, ?_, hsq⟩⟩
    rw [pathClear_iff, (ray_split hok hd hl).2.2] at hclear
    exact fun y hy => hclear y (List.mem_reverse.mpr hy)

def isPiece (o : Option Piece) (c : Color) (k : PieceKind) : Bool :=
  match o with
  | some p => p.color == c && p.kind == k
  | none => false

theorem isPiece_iff {o : Option Piece} {c : Color} {k : PieceKind} :
    isPiece o c k = true ↔ o = some ⟨c, k⟩ := by
  rcases o with _ | ⟨pc, pk⟩ <;> simp [isPiece]

/-- Whether a piece of color `attacker` attacks `target`. Knights, kings and
    pawns are looked up at their offsets from `target`. Sliders are the first
    piece along a ray from `target`. -/
def fastIsAttacked (board : Board) (attacker : Color) (target : Square) : Bool :=
  (knightSquares target).any (fun sq => isPiece (board sq) attacker .knight) ||
  (kingSquares target).any (fun sq => isPiece (board sq) attacker .king) ||
  (pawnSources attacker target).any (fun sq => isPiece (board sq) attacker .pawn) ||
  orthoDirs.any (fun d => (firstPiece board (ray target d)).any fun p =>
    p.color == attacker && (p.kind == .rook || p.kind == .queen)) ||
  diagDirs.any (fun d => (firstPiece board (ray target d)).any fun p =>
    p.color == attacker && (p.kind == .bishop || p.kind == .queen))

theorem fastIsAttacked_iff {board : Board} {attacker : Color} {target : Square} :
    fastIsAttacked board attacker target = true ↔ IsAttacked board attacker target := by
  have ortho := fun p => seen_iff orthoOK orthoCover (board := board) (target := target) (p := p)
  have diag := fun p => seen_iff diagOK diagCover (board := board) (target := target) (p := p)
  unfold IsAttacked
  simp only [fastIsAttacked, Bool.or_eq_true, List.any_eq_true, isPiece_iff, Option.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ((((⟨sq, hmem, hsq⟩ | ⟨sq, hmem, hsq⟩) | ⟨sq, hmem, hsq⟩) |
      ⟨d, hd, p, hfirst, hcol, hkind⟩) | ⟨d, hd, p, hfirst, hcol, hkind⟩)
    · refine ⟨sq, ?_⟩
      rw [hsq]
      exact ⟨rfl, mem_knightSquares'.mp hmem⟩
    · refine ⟨sq, ?_⟩
      rw [hsq]
      exact ⟨rfl, mem_kingSquares'.mp hmem⟩
    · refine ⟨sq, ?_⟩
      rw [hsq]
      exact ⟨rfl, mem_pawnSources.mp hmem⟩
    · obtain ⟨sq, hsq, hline, hclear⟩ := (ortho p).mp ⟨d, hd, hfirst⟩
      obtain ⟨hne, hgeom⟩ := orthoLine_iff'.mp hline
      refine ⟨sq, ?_⟩
      rw [hsq]
      refine ⟨hcol, ?_⟩
      rcases hkind with hk | hk
      · simp only [PieceAttacks, hk]
        exact ⟨hne, hgeom, hclear⟩
      · simp only [PieceAttacks, hk]
        exact ⟨hne, hgeom.elim Or.inl (fun h => Or.inr (Or.inl h)), hclear⟩
    · obtain ⟨sq, hsq, hline, hclear⟩ := (diag p).mp ⟨d, hd, hfirst⟩
      obtain ⟨hne, hgeom⟩ := diagLine_iff'.mp hline
      refine ⟨sq, ?_⟩
      rw [hsq]
      refine ⟨hcol, ?_⟩
      rcases hkind with hk | hk
      · simp only [PieceAttacks, hk]
        exact ⟨hne, hgeom, hclear⟩
      · simp only [PieceAttacks, hk]
        exact ⟨hne, Or.inr (Or.inr hgeom), hclear⟩
  · rintro ⟨sq, hsq⟩
    cases hb : board sq with
    | none => simp [hb] at hsq
    | some p =>
      simp only [hb] at hsq
      obtain ⟨hcol, hatt⟩ := hsq
      have hp : p = ⟨attacker, p.kind⟩ := by cases p; simp_all
      cases hk : p.kind with
      | knight =>
        rw [hk] at hp
        simp only [PieceAttacks, hk] at hatt
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨sq, mem_knightSquares'.mpr hatt, hb.trans (congrArg some hp)⟩)))
      | king =>
        rw [hk] at hp
        simp only [PieceAttacks, hk] at hatt
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨sq, mem_kingSquares'.mpr hatt, hb.trans (congrArg some hp)⟩)))
      | pawn =>
        rw [hk] at hp
        simp only [PieceAttacks, hk, hcol] at hatt
        exact Or.inl (Or.inl (Or.inr ⟨sq, mem_pawnSources.mpr hatt, hb.trans (congrArg some hp)⟩))
      | rook =>
        simp only [PieceAttacks, hk] at hatt
        obtain ⟨d, hd, hfirst⟩ := (ortho p).mpr
          ⟨sq, hb, orthoLine_iff'.mpr ⟨hatt.1, hatt.2.1⟩, hatt.2.2⟩
        exact Or.inl (Or.inr ⟨d, hd, p, hfirst, hcol, Or.inl hk⟩)
      | bishop =>
        simp only [PieceAttacks, hk] at hatt
        obtain ⟨d, hd, hfirst⟩ := (diag p).mpr
          ⟨sq, hb, diagLine_iff'.mpr ⟨hatt.1, hatt.2.1⟩, hatt.2.2⟩
        exact Or.inr ⟨d, hd, p, hfirst, hcol, Or.inl hk⟩
      | queen =>
        simp only [PieceAttacks, hk] at hatt
        rcases hatt.2.1 with h0 | h0 | h0
        · obtain ⟨d, hd, hfirst⟩ := (ortho p).mpr
            ⟨sq, hb, orthoLine_iff'.mpr ⟨hatt.1, Or.inl h0⟩, hatt.2.2⟩
          exact Or.inl (Or.inr ⟨d, hd, p, hfirst, hcol, Or.inr hk⟩)
        · obtain ⟨d, hd, hfirst⟩ := (ortho p).mpr
            ⟨sq, hb, orthoLine_iff'.mpr ⟨hatt.1, Or.inr h0⟩, hatt.2.2⟩
          exact Or.inl (Or.inr ⟨d, hd, p, hfirst, hcol, Or.inr hk⟩)
        · obtain ⟨d, hd, hfirst⟩ := (diag p).mpr
            ⟨sq, hb, diagLine_iff'.mpr ⟨hatt.1, h0⟩, hatt.2.2⟩
          exact Or.inr ⟨d, hd, p, hfirst, hcol, Or.inr hk⟩

/-- Whether a king of color `c` is attacked. -/
def fastInCheck (board : Board) (c : Color) : Bool :=
  Square.all.any fun sq => isPiece (board sq) c .king && fastIsAttacked board c.opponent sq

theorem fastInCheck_iff {board : Board} {c : Color} :
    fastInCheck board c = true ↔ InCheck board c := by
  simp only [fastInCheck, List.any_eq_true, Bool.and_eq_true, isPiece_iff, fastIsAttacked_iff,
    InCheck]
  exact ⟨fun ⟨sq, _, h⟩ => ⟨sq, h⟩, fun ⟨sq, h⟩ => ⟨sq, Square.mem_all sq, h⟩⟩

theorem fastInCheck_eq (board : Board) (c : Color) :
    fastInCheck board c = decide (InCheck board c) := by
  rw [Bool.eq_iff_iff, fastInCheck_iff, decide_eq_true_iff]

/-! ## A board stored as data

`Board` is a function, and `Board.set` wraps it in another function, so a
lookup after `n` updates costs `n` comparisons. `PBoard` stores the 64
entries in eight records of eight fields. Lookups and updates take constant
time in compiled code, and the kernel reduces them by projections. -/

/-- Eight values, indexed by a file or a rank. -/
structure Oct (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  x6 : α
  x7 : α

namespace Oct

def get (o : Oct α) : Nat → α
  | 0 => o.x0
  | 1 => o.x1
  | 2 => o.x2
  | 3 => o.x3
  | 4 => o.x4
  | 5 => o.x5
  | 6 => o.x6
  | _ => o.x7

def set (o : Oct α) (v : α) : Nat → Oct α
  | 0 => { o with x0 := v }
  | 1 => { o with x1 := v }
  | 2 => { o with x2 := v }
  | 3 => { o with x3 := v }
  | 4 => { o with x4 := v }
  | 5 => { o with x5 := v }
  | 6 => { o with x6 := v }
  | _ => { o with x7 := v }

@[inline] def ofFn (f : Fin 8 → α) : Oct α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

theorem get_ofFn (f : Fin 8 → α) (i : Fin 8) : (ofFn f).get i.val = f i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem get_set (o : Oct α) (v : α) (i j : Fin 8) :
    (o.set v i.val).get j.val = if j = i then v else o.get j.val := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨0, _⟩, ⟨7, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨7, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩
  | ⟨4, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨6, _⟩ | ⟨4, _⟩, ⟨7, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩
  | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨5, _⟩, ⟨6, _⟩ | ⟨5, _⟩, ⟨7, _⟩
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩
  | ⟨6, _⟩, ⟨4, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨6, _⟩, ⟨7, _⟩
  | ⟨7, _⟩, ⟨0, _⟩ | ⟨7, _⟩, ⟨1, _⟩ | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩
  | ⟨7, _⟩, ⟨4, _⟩ | ⟨7, _⟩, ⟨5, _⟩ | ⟨7, _⟩, ⟨6, _⟩ | ⟨7, _⟩, ⟨7, _⟩ => rfl

end Oct

/-- A packed board: eight ranks of eight squares. -/
abbrev PBoard := Oct (Oct (Option Piece))

namespace PBoard

def get (pb : PBoard) (sq : Square) : Option Piece :=
  (Oct.get pb sq.rank.val).get sq.file.val

def set (pb : PBoard) (sq : Square) (p : Option Piece) : PBoard :=
  Oct.set pb ((Oct.get pb sq.rank.val).set p sq.file.val) sq.rank.val

theorem get_set (pb : PBoard) (sq s : Square) (p : Option Piece) :
    (pb.set sq p).get s = if s = sq then p else pb.get s := by
  unfold get set
  rw [Oct.get_set]
  by_cases hr : s.rank = sq.rank
  · rw [if_pos hr, hr, Oct.get_set]
    by_cases hf : s.file = sq.file
    · have : s = sq := by cases s; cases sq; simp_all
      simp [this]
    · have : s ≠ sq := fun h => hf (by rw [h])
      simp [hf, this]
  · have : s ≠ sq := fun h => hr (by rw [h])
    simp [hr, this]

@[inline] def ofBoard (b : Board) : PBoard :=
  Oct.ofFn fun r => Oct.ofFn fun f => b ⟨f, r⟩

theorem get_ofBoard (b : Board) (sq : Square) : (ofBoard b).get sq = b sq := by
  simp only [get, ofBoard, Oct.get_ofFn]

def toBoard (pb : PBoard) : Board := ⟨pb.get⟩

@[simp] theorem toBoard_apply (pb : PBoard) (sq : Square) : pb.toBoard sq = pb.get sq := rfl

theorem toBoard_ofBoard (b : Board) : (ofBoard b).toBoard = b :=
  Board.ext fun sq => get_ofBoard b sq

theorem toBoard_set (pb : PBoard) (sq : Square) (p : Option Piece) :
    (pb.set sq p).toBoard = pb.toBoard.set sq p :=
  Board.ext fun s => by simp [get_set, Board.set]

end PBoard

/-- `applyBoard` on a packed board. -/
def applyPB (pb : PBoard) (m : Move) : PBoard :=
  match pb.get m.fromSq with
  | none => pb
  | some piece =>
    if piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2 then
      let b1 := (pb.set m.fromSq none).set m.toSq (some piece)
      if m.toSq = Square.g1 then
        (b1.set Square.h1 none).set Square.f1 (some ⟨.white, .rook⟩)
      else if m.toSq = Square.c1 then
        (b1.set Square.a1 none).set Square.d1 (some ⟨.white, .rook⟩)
      else if m.toSq = Square.g8 then
        (b1.set Square.h8 none).set Square.f8 (some ⟨.black, .rook⟩)
      else if m.toSq = Square.c8 then
        (b1.set Square.a8 none).set Square.d8 (some ⟨.black, .rook⟩)
      else
        b1
    else if piece.kind = .pawn ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧
        pb.get m.toSq = none then
      let capSq : Square := ⟨m.toSq.file, m.fromSq.rank⟩
      ((pb.set m.fromSq none).set capSq none).set m.toSq (some piece)
    else
      let newKind :=
        match m.promotion with
        | some pk => pk.toPieceKind
        | none => piece.kind
      (pb.set m.fromSq none).set m.toSq (some ⟨piece.color, newKind⟩)

theorem toBoard_applyPB (pb : PBoard) (m : Move) :
    (applyPB pb m).toBoard = applyBoard pb.toBoard m := by
  unfold applyPB applyBoard
  simp only [PBoard.toBoard_apply]
  cases pb.get m.fromSq with
  | none => rfl
  | some piece =>
    simp only
    split
    · split
      · simp only [PBoard.toBoard_set]
      · split
        · simp only [PBoard.toBoard_set]
        · split
          · simp only [PBoard.toBoard_set]
          · split
            · simp only [PBoard.toBoard_set]
            · simp only [PBoard.toBoard_set]
    · split
      · simp only [PBoard.toBoard_set]
      · simp only [PBoard.toBoard_set]
        rfl

/-! ## King safety after a move

Testing every king square after every candidate repeats most of the work.
When no king is in check, a move of another piece can only expose a king
along the line through the square it leaves, so one ray decides it. -/

/-- Biased direction from `t` to `x`. -/
def dirOf (t x : Square) : Nat × Nat := (sgn t.file.val x.file.val, sgn t.rank.val x.rank.val)

/-- Each square on a ray lies in the direction of that ray. -/
def raysDir (dirs : List (Nat × Nat)) : Bool :=
  Square.all.all fun t => dirs.all fun d => (ray t d).all fun x =>
    Nat.beq (sgn t.file.val x.file.val) d.1 && Nat.beq (sgn t.rank.val x.rank.val) d.2

theorem orthoDir : raysDir orthoDirs = true := by decide +kernel
theorem diagDir : raysDir diagDirs = true := by decide +kernel

theorem ray_dir {dirs : List (Nat × Nat)} (h : raysDir dirs = true) {t : Square}
    {d : Nat × Nat} (hd : d ∈ dirs) {x : Square} (hx : x ∈ ray t d) : dirOf t x = d := by
  simp only [raysDir, List.all_eq_true, Bool.and_eq_true, beq_true_iff] at h
  obtain ⟨h1, h2⟩ := h t (Square.mem_all t) d hd x hx
  exact Prod.ext h1 h2

theorem ray_mem {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (hok : raysOK line dirs = true) {t : Square} {d : Nat × Nat} (hd : d ∈ dirs)
    {x : Square} (hx : x ∈ ray t d) : line t x = true := by
  obtain ⟨pre, post, hl⟩ := List.append_of_mem hx
  exact (ray_split hok hd hl).1

theorem dirOf_mem_ortho {t x : Square} (h : orthoLine t x = true) : dirOf t x ∈ orthoDirs := by
  simp only [orthoLine, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_true_iff,
    beq_false_iff] at h
  simp only [dirOf, sgn, orthoDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  repeat' split
  all_goals omega

theorem dirOf_mem_diag {t x : Square} (h : diagLine t x = true) : dirOf t x ∈ diagDirs := by
  simp only [diagLine, Bool.and_eq_true, Bool.not_eq_true', beq_true_iff, beq_false_iff] at h
  simp only [dirOf, sgn, diagDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  repeat' split
  all_goals omega

theorem not_ortho_of_diag {t x : Square} (h : diagLine t x = true) : orthoLine t x = false := by
  simp only [diagLine, Bool.and_eq_true, Bool.not_eq_true', beq_true_iff, beq_false_iff] at h
  simp only [orthoLine, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    beq_true_iff, beq_false_iff]
  omega

theorem attacked_of_ortho {board : Board} {attacker : Color} {target sq : Square} {p : Piece}
    (hsq : board sq = some p) (hcol : p.color = attacker)
    (hkind : p.kind = .rook ∨ p.kind = .queen) (hline : orthoLine target sq = true)
    (hclear : PathClear board sq target) : IsAttacked board attacker target := by
  obtain ⟨hne, hgeom⟩ := orthoLine_iff'.mp hline
  refine ⟨sq, ?_⟩
  rw [hsq]
  refine ⟨hcol, ?_⟩
  rcases hkind with hk | hk
  · simp only [PieceAttacks, hk]
    exact ⟨hne, hgeom, hclear⟩
  · simp only [PieceAttacks, hk]
    exact ⟨hne, hgeom.elim Or.inl (fun h => Or.inr (Or.inl h)), hclear⟩

theorem attacked_of_diag {board : Board} {attacker : Color} {target sq : Square} {p : Piece}
    (hsq : board sq = some p) (hcol : p.color = attacker)
    (hkind : p.kind = .bishop ∨ p.kind = .queen) (hline : diagLine target sq = true)
    (hclear : PathClear board sq target) : IsAttacked board attacker target := by
  obtain ⟨hne, hgeom⟩ := diagLine_iff'.mp hline
  refine ⟨sq, ?_⟩
  rw [hsq]
  refine ⟨hcol, ?_⟩
  rcases hkind with hk | hk
  · simp only [PieceAttacks, hk]
    exact ⟨hne, hgeom, hclear⟩
  · simp only [PieceAttacks, hk]
    exact ⟨hne, Or.inr (Or.inr hgeom), hclear⟩

/-- Whether a slider of color `attacker` is the first piece seen from `k`
    in the direction of `src`. -/
def discovered (board : Board) (attacker : Color) (k src : Square) : Bool :=
  if orthoLine k src then
    (firstPiece board (ray k (dirOf k src))).any fun p =>
      p.color == attacker && (p.kind == .rook || p.kind == .queen)
  else if diagLine k src then
    (firstPiece board (ray k (dirOf k src))).any fun p =>
      p.color == attacker && (p.kind == .bishop || p.kind == .queen)
  else false

theorem aligned_of_discovered {board : Board} {attacker : Color} {k src : Square}
    (h : discovered board attacker k src = true) :
    (orthoLine k src || diagLine k src) = true := by
  unfold discovered at h
  split at h
  · next hl => simp [hl]
  · split at h
    · next hl => simp [hl]
    · contradiction

theorem attacked_of_discovered {board : Board} {attacker : Color} {k src : Square}
    (h : discovered board attacker k src = true) : IsAttacked board attacker k := by
  unfold discovered at h
  split at h
  · next hline =>
    simp only [Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨p, hfirst, hcol, hkind⟩ := h
    obtain ⟨sq, hsq, hl, hclear⟩ :=
      (seen_iff orthoOK orthoCover).mp ⟨_, dirOf_mem_ortho hline, hfirst⟩
    exact attacked_of_ortho hsq hcol hkind hl hclear
  · split at h
    · next hline =>
      simp only [Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨p, hfirst, hcol, hkind⟩ := h
      obtain ⟨sq, hsq, hl, hclear⟩ :=
        (seen_iff diagOK diagCover).mp ⟨_, dirOf_mem_diag hline, hfirst⟩
      exact attacked_of_diag hsq hcol hkind hl hclear
    · contradiction

/-- A slider whose clear path to `k` passes over `src` is the first piece
    seen from `k` in the direction of `src`. -/
theorem first_of_between {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (hok : raysOK line dirs = true) (hcover : raysCover line dirs = true)
    (hdir : raysDir dirs = true) {board : Board} {k sq src : Square} {p : Piece}
    (hsq : board sq = some p) (hline : line k sq = true) (hclear : PathClear board sq k)
    (hmem : src ∈ between sq k) :
    line k src = true ∧ firstPiece board (ray k (dirOf k src)) = some p := by
  obtain ⟨d, hd, hray⟩ := ray_cover hcover hline
  obtain ⟨pre, post, hl⟩ := List.append_of_mem hray
  have hbetween := (ray_split hok hd hl).2.2
  rw [hbetween] at hmem
  have hsrc : src ∈ ray k d := by
    rw [hl]
    exact List.mem_append_left _ (List.mem_reverse.mp hmem)
  refine ⟨ray_mem hok hd hsrc, ?_⟩
  rw [ray_dir hdir hd hsrc]
  refine firstPiece_eq_some.mpr ⟨pre, sq, post, hl, ?_, hsq⟩
  rw [pathClear_iff, hbetween] at hclear
  exact fun y hy => hclear y (List.mem_reverse.mpr hy)

/-- If `k` was not attacked and a piece of color `c` then moves from `src`
    to `dst`, any new attack on `k` comes along the line through `src`. -/
theorem discovered_of_attacked {board : Board} {c : Color} {src dst k : Square} {q : Piece}
    (hq : q.color = c) (hne : src ≠ dst) (hsafe : ¬ IsAttacked board c.opponent k)
    (hatt : IsAttacked ((board.set src none).set dst (some q)) c.opponent k) :
    discovered ((board.set src none).set dst (some q)) c.opponent k src = true := by
  have hlook : ∀ y, ((board.set src none).set dst (some q)) y =
      if y = dst then some q else if y = src then none else board y := by
    intro y
    simp only [Board.set]
  generalize (board.set src none).set dst (some q) = board' at hlook hatt ⊢
  obtain ⟨sq, hsq⟩ := hatt
  cases hp : board' sq with
  | none => simp [hp] at hsq
  | some p =>
    simp only [hp] at hsq
    obtain ⟨hcol, hpa⟩ := hsq
    have hsd : sq ≠ dst := by
      rintro rfl
      rw [hlook, if_pos rfl] at hp
      rw [← Option.some.inj hp, hq] at hcol
      exact Color.self_ne_opponent c hcol
    have hss : sq ≠ src := by
      rintro rfl
      rw [hlook, if_neg hne, if_pos rfl] at hp
      contradiction
    have hb : board sq = some p := by
      rw [hlook, if_neg hsd, if_neg hss] at hp
      exact hp
    have transfer : PathClear board' sq k → src ∉ between sq k → PathClear board sq k := by
      intro hclear hnot
      rw [pathClear_iff] at hclear ⊢
      intro y hy
      have hy' := hclear y hy
      have hyd : y ≠ dst := by
        rintro rfl
        rw [hlook, if_pos rfl] at hy'
        contradiction
      have hys : y ≠ src := by
        rintro rfl
        exact hnot hy
      rw [hlook, if_neg hyd, if_neg hys] at hy'
      exact hy'
    have old : PieceAttacks board p sq k → False :=
      fun h => hsafe ⟨sq, by rw [hb]; exact ⟨hcol, h⟩⟩
    have ortho : (p.kind = .rook ∨ p.kind = .queen) → orthoLine k sq = true →
        PathClear board' sq k → src ∈ between sq k → discovered board' c.opponent k src = true := by
      intro hkind hline hclear hmem
      obtain ⟨hl, hfirst⟩ := first_of_between orthoOK orthoCover orthoDir hp hline hclear hmem
      unfold discovered
      rw [if_pos hl, hfirst]
      rcases hkind with hk | hk <;> simp [hcol, hk]
    have diag : (p.kind = .bishop ∨ p.kind = .queen) → diagLine k sq = true →
        PathClear board' sq k → src ∈ between sq k → discovered board' c.opponent k src = true := by
      intro hkind hline hclear hmem
      obtain ⟨hl, hfirst⟩ := first_of_between diagOK diagCover diagDir hp hline hclear hmem
      unfold discovered
      rw [if_neg (by simp [not_ortho_of_diag hl]), if_pos hl, hfirst]
      rcases hkind with hk | hk <;> simp [hcol, hk]
    cases hk : p.kind with
    | king =>
      simp only [PieceAttacks, hk] at hpa
      exact (old (by simp only [PieceAttacks, hk]; exact hpa)).elim
    | knight =>
      simp only [PieceAttacks, hk] at hpa
      exact (old (by simp only [PieceAttacks, hk]; exact hpa)).elim
    | pawn =>
      simp only [PieceAttacks, hk] at hpa
      exact (old (by simp only [PieceAttacks, hk]; exact hpa)).elim
    | rook =>
      simp only [PieceAttacks, hk] at hpa
      by_cases hmem : src ∈ between sq k
      · exact ortho (Or.inl hk) (orthoLine_iff'.mpr ⟨hpa.1, hpa.2.1⟩) hpa.2.2 hmem
      · exact (old (by simp only [PieceAttacks, hk]
                       exact ⟨hpa.1, hpa.2.1, transfer hpa.2.2 hmem⟩)).elim
    | bishop =>
      simp only [PieceAttacks, hk] at hpa
      by_cases hmem : src ∈ between sq k
      · exact diag (Or.inl hk) (diagLine_iff'.mpr ⟨hpa.1, hpa.2.1⟩) hpa.2.2 hmem
      · exact (old (by simp only [PieceAttacks, hk]
                       exact ⟨hpa.1, hpa.2.1, transfer hpa.2.2 hmem⟩)).elim
    | queen =>
      simp only [PieceAttacks, hk] at hpa
      by_cases hmem : src ∈ between sq k
      · rcases hpa.2.1 with h0 | h0 | h0
        · exact ortho (Or.inr hk) (orthoLine_iff'.mpr ⟨hpa.1, Or.inl h0⟩) hpa.2.2 hmem
        · exact ortho (Or.inr hk) (orthoLine_iff'.mpr ⟨hpa.1, Or.inr h0⟩) hpa.2.2 hmem
        · exact diag (Or.inr hk) (diagLine_iff'.mpr ⟨hpa.1, h0⟩) hpa.2.2 hmem
      · exact (old (by simp only [PieceAttacks, hk]
                       exact ⟨hpa.1, hpa.2.1, transfer hpa.2.2 hmem⟩)).elim

/-- The board after a move that neither castles nor captures en passant. -/
theorem applyBoard_normal {board : Board} {m : Move} {piece : Piece}
    (hp : board m.fromSq = some piece)
    (hk : ¬(piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2))
    (he : ¬(piece.kind = .pawn ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧
      board m.toSq = none)) :
    applyBoard board m = (board.set m.fromSq none).set m.toSq
      (some ⟨piece.color, match m.promotion with
        | some pk => pk.toPieceKind
        | none => piece.kind⟩) := by
  unfold applyBoard
  simp only [hp]
  rw [if_neg hk, if_neg he]
  rfl

/-- Whether the kings of color `c` are safe after the pseudo-legal move `m`
    of `piece`. `kings` lists their squares before the move and `inCheck`
    says whether one of them is attacked. -/
def safe (pb : PBoard) (c : Color) (kings : List Square) (inCheck : Bool) (piece : Piece)
    (m : Move) : Bool :=
  if (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) ∨
      (piece.kind = .pawn ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧
        pb.get m.toSq = none) then
    -- Castling and en passant change more than two squares.
    !fastInCheck (applyPB pb m).toBoard c
  else if piece.kind = .king then
    let after := (applyPB pb m).toBoard
    !(fastIsAttacked after c.opponent m.toSq ||
      kings.any fun k => k != m.fromSq && fastIsAttacked after c.opponent k)
  else if inCheck then
    let after := (applyPB pb m).toBoard
    !kings.any fun k => fastIsAttacked after c.opponent k
  else
    !kings.any fun k => (orthoLine k m.fromSq || diagLine k m.fromSq) &&
      discovered (applyPB pb m).toBoard c.opponent k m.fromSq

theorem safe_iff {pos : Position} {pb : PBoard} (h : pb.toBoard = pos.board)
    {kings : List Square}
    (hkings : ∀ sq, sq ∈ kings ↔ pos.board sq = some ⟨pos.sideToMove, .king⟩)
    {inCheck : Bool} (hchk : inCheck = true ↔ InCheck pos.board pos.sideToMove)
    {m : Move} {piece : Piece} (hpseudo : IsPseudoLegalMove pos m)
    (hp : pos.board m.fromSq = some piece) :
    safe pb pos.sideToMove kings inCheck piece m = true ↔
      ¬ InCheck (applyBoard pos.board m) pos.sideToMove := by
  have hget : ∀ sq, pb.get sq = pos.board sq := fun sq => congrArg (· sq) h
  unfold safe
  simp only [toBoard_applyPB, h, hget]
  split
  · simp only [Bool.not_eq_true', ← Bool.not_eq_true, fastInCheck_iff]
  · next hspecial =>
    have hboard := applyBoard_normal hp (fun hk => hspecial (Or.inl hk))
      (fun he => hspecial (Or.inr he))
    obtain ⟨hne, htarget, hfrom⟩ := hpseudo
    simp only [hp] at hfrom
    obtain ⟨hcol, hkind⟩ := hfrom
    have hto : pos.board m.toSq ≠ some ⟨pos.sideToMove, .king⟩ := by
      intro hto
      simp only [hto] at htarget
      exact Color.self_ne_opponent _ htarget.1
    have hnew : (⟨piece.color, match m.promotion with
        | some pk => pk.toPieceKind
        | none => piece.kind⟩ : Piece) = ⟨pos.sideToMove, .king⟩ ↔ piece.kind = .king := by
      rw [hcol]
      constructor
      · intro heq
        have hkd := congrArg Piece.kind heq
        cases hprom : m.promotion with
        | none => simpa [hprom] using hkd
        | some pk =>
          simp only [hprom] at hkd
          exact absurd hkd (PromotionPiece.toPieceKind_ne_king pk)
      · intro hking
        have hprom : m.promotion = none := by
          simp only [hking] at hkind
          rcases hkind with ⟨hprom, -⟩ | hcastle
          · exact hprom
          · exact hcastle.1
        simp [hprom, hking]
    obtain ⟨q, hboard, hqcol, hnew⟩ : ∃ q : Piece,
        applyBoard pos.board m = (pos.board.set m.fromSq none).set m.toSq (some q) ∧
        q.color = pos.sideToMove ∧ (q = ⟨pos.sideToMove, .king⟩ ↔ piece.kind = .king) :=
      ⟨_, hboard, hcol, hnew⟩
    have hafter : ∀ sq, applyBoard pos.board m sq = some ⟨pos.sideToMove, .king⟩ ↔
        (piece.kind = .king ∧ sq = m.toSq) ∨
          (sq ≠ m.fromSq ∧ pos.board sq = some ⟨pos.sideToMove, .king⟩) := by
      intro sq
      rw [hboard]
      simp only [Board.set]
      by_cases h1 : sq = m.toSq
      · subst h1
        simp only [↓reduceIte, Option.some.injEq, hnew, and_true]
        constructor
        · exact Or.inl
        · rintro (hk | ⟨-, hk⟩)
          · exact hk
          · exact absurd hk hto
      · by_cases h2 : sq = m.fromSq
        · subst h2
          simp [h1]
        · simp [h1, h2]
    have hcheck : InCheck (applyBoard pos.board m) pos.sideToMove ↔
        (piece.kind = .king ∧
          IsAttacked (applyBoard pos.board m) pos.sideToMove.opponent m.toSq) ∨
        ∃ k, k ∈ kings ∧ k ≠ m.fromSq ∧
          IsAttacked (applyBoard pos.board m) pos.sideToMove.opponent k := by
      unfold InCheck
      constructor
      · rintro ⟨sq, hsq, hatt⟩
        rcases (hafter sq).mp hsq with ⟨hk, rfl⟩ | ⟨hsrc, hold⟩
        · exact Or.inl ⟨hk, hatt⟩
        · exact Or.inr ⟨sq, (hkings sq).mpr hold, hsrc, hatt⟩
      · rintro (⟨hk, hatt⟩ | ⟨k, hk, hsrc, hatt⟩)
        · exact ⟨m.toSq, (hafter _).mpr (Or.inl ⟨hk, rfl⟩), hatt⟩
        · exact ⟨k, (hafter _).mpr (Or.inr ⟨hsrc, (hkings k).mp hk⟩), hatt⟩
    rw [hcheck]
    split
    · next hking =>
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, fastIsAttacked_iff,
        List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_exists, not_and, not_or, hking,
        true_and]
    · next hking =>
      have hsrc : ∀ k, k ∈ kings → k ≠ m.fromSq := by
        intro k hk heq
        rw [heq, hkings, hp] at hk
        exact hking (congrArg Piece.kind (Option.some.inj hk))
      split
      · simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, fastIsAttacked_iff,
          hking, false_and, false_or, not_exists, not_and]
        exact ⟨fun hall k hk _ => hall k hk, fun hall k hk => hall k hk (hsrc k hk)⟩
      · next hnot =>
        have hsafe : ∀ k, k ∈ kings → ¬ IsAttacked pos.board pos.sideToMove.opponent k :=
          fun k hk hatt => hnot (hchk.mpr ⟨k, (hkings k).mp hk, hatt⟩)
        simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, Bool.and_eq_true,
          hking, false_and, false_or, not_exists, not_and]
        rw [hboard]
        constructor
        · intro hall k hk _ hatt
          have hdisc := discovered_of_attacked hqcol hne (hsafe k hk) hatt
          exact hall k hk (aligned_of_discovered hdisc) hdisc
        · intro hall k hk _ hdisc
          exact hall k hk (hsrc k hk) (attacked_of_discovered hdisc)

/-! ## Candidate moves -/

/-- Squares that the piece on `src` may move to, before any test of legality.
    Sliders stop at the first occupied square. -/
def dests (board : Board) (src : Square) (piece : Piece) : List Square :=
  match piece.kind with
  | .king => kingSquares src ++ castleDests src
  | .knight => knightSquares src
  | .rook => orthoDirs.flatMap fun d => slide board (ray src d)
  | .bishop => diagDirs.flatMap fun d => slide board (ray src d)
  | .queen => (orthoDirs ++ diagDirs).flatMap fun d => slide board (ray src d)
  | .pawn => pawnDests piece.color src

/-- Candidate moves of the piece on `src`, with every promotion choice. -/
def candidates (board : Board) (src : Square) (piece : Piece) : List Move :=
  if piece.kind = .pawn then
    (dests board src piece).flatMap fun dst =>
      if dst.rank = pawnPromoRank piece.color then
        PromotionPiece.all.map fun pk => ⟨src, dst, some pk⟩
      else [⟨src, dst, none⟩]
  else (dests board src piece).map fun dst => ⟨src, dst, none⟩

theorem castle_dest {pos : Position} {m : Move} (h : IsCastleMove pos m) :
    m.toSq ∈ castleDests m.fromSq := by
  obtain ⟨-, h⟩ := h
  cases hc : pos.sideToMove <;> simp only [hc] at h <;>
    rcases h with ⟨-, hf, ht, -⟩ | ⟨-, hf, ht, -⟩ <;> simp [castleDests, hf, ht] <;> decide

/-- Every pseudo-legal move is among the candidates of its piece. -/
theorem mem_candidates {pos : Position} {m : Move} {piece : Piece}
    (h : IsPseudoLegalMove pos m) (hp : pos.board m.fromSq = some piece) :
    m ∈ candidates pos.board m.fromSq piece := by
  obtain ⟨hne, -, hfrom⟩ := h
  simp only [hp] at hfrom
  obtain ⟨hcol, hk⟩ := hfrom
  have plain : m.promotion = none → m.toSq ∈ dests pos.board m.fromSq piece →
      piece.kind ≠ .pawn → m ∈ candidates pos.board m.fromSq piece := by
    intro hprom hmem hkind
    simp only [candidates, hkind, ↓reduceIte, List.mem_map]
    refine ⟨m.toSq, hmem, ?_⟩
    cases m
    simp_all
  cases hpk : piece.kind with
  | king =>
    simp only [hpk] at hk
    rcases hk with ⟨hprom, hatt⟩ | hcastle
    · refine plain hprom ?_ (by simp [hpk])
      simp only [dests, hpk, List.mem_append]
      exact Or.inl (mem_kingSquares.mpr (by simpa [PieceAttacks, hpk] using hatt))
    · refine plain hcastle.1 ?_ (by simp [hpk])
      simp only [dests, hpk, List.mem_append]
      exact Or.inr (castle_dest hcastle)
  | knight =>
    simp only [hpk] at hk
    refine plain hk.1 ?_ (by simp [hpk])
    simp only [dests, hpk]
    exact mem_knightSquares.mpr (by simpa [PieceAttacks, hpk] using hk.2)
  | rook =>
    simp only [hpk] at hk
    refine plain hk.1 ?_ (by simp [hpk])
    have hatt := hk.2
    simp only [PieceAttacks, hpk] at hatt
    simp only [dests, hpk]
    exact mem_slide_of_pathClear orthoOK orthoCover (orthoLine_iff.mpr ⟨hne, hatt.2.1⟩) hatt.2.2
  | bishop =>
    simp only [hpk] at hk
    refine plain hk.1 ?_ (by simp [hpk])
    have hatt := hk.2
    simp only [PieceAttacks, hpk] at hatt
    simp only [dests, hpk]
    exact mem_slide_of_pathClear diagOK diagCover (diagLine_iff.mpr ⟨hne, hatt.2.1⟩) hatt.2.2
  | queen =>
    simp only [hpk] at hk
    refine plain hk.1 ?_ (by simp [hpk])
    have hatt := hk.2
    simp only [PieceAttacks, hpk] at hatt
    simp only [dests, hpk, List.flatMap_append, List.mem_append]
    rcases hatt.2.1 with h0 | h0 | h0
    · exact Or.inl (mem_slide_of_pathClear orthoOK orthoCover
        (orthoLine_iff.mpr ⟨hne, Or.inl h0⟩) hatt.2.2)
    · exact Or.inl (mem_slide_of_pathClear orthoOK orthoCover
        (orthoLine_iff.mpr ⟨hne, Or.inr h0⟩) hatt.2.2)
    · exact Or.inr (mem_slide_of_pathClear diagOK diagCover
        (diagLine_iff.mpr ⟨hne, h0⟩) hatt.2.2)
  | pawn =>
    simp only [hpk] at hk
    obtain ⟨-, hpromo, hmove⟩ := hk
    have hdest : m.toSq ∈ pawnDests piece.color m.fromSq := by
      rw [hcol]
      apply mem_pawnDests
      rcases hmove with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | hep
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hep.2.1, hep.2.2.1⟩)
    simp only [candidates, hpk, ↓reduceIte, List.mem_flatMap, dests]
    refine ⟨m.toSq, hdest, ?_⟩
    rw [hcol]
    by_cases hrank : m.toSq.rank = pawnPromoRank pos.sideToMove
    · simp only [hrank, ↓reduceIte, List.mem_map]
      have hsome := hpromo.mp hrank
      cases hprom : m.promotion with
      | none => simp [hprom] at hsome
      | some pk =>
        refine ⟨pk, PromotionPiece.mem_all pk, ?_⟩
        cases m
        simp_all
    · simp only [hrank, ↓reduceIte, List.mem_singleton]
      have hnone : ¬ m.promotion.isSome = true := fun hs => hrank (hpromo.mpr hs)
      cases hprom : m.promotion with
      | none =>
        cases m
        simp_all
      | some pk => simp [hprom] at hnone

theorem fromSq_of_mem_candidates {board : Board} {src : Square} {piece : Piece} {m : Move}
    (h : m ∈ candidates board src piece) : m.fromSq = src := by
  simp only [candidates] at h
  split at h
  · obtain ⟨dst, -, hdst⟩ := List.mem_flatMap.mp h
    split at hdst
    · obtain ⟨pk, -, rfl⟩ := List.mem_map.mp hdst
      rfl
    · rw [List.mem_singleton.mp hdst]
  · obtain ⟨dst, -, rfl⟩ := List.mem_map.mp h
    rfl

/-! ## Pseudo-legal moves

A piece other than a pawn reaches exactly the squares listed for it, so its
moves only need the test that the destination holds no piece of its own
color and no king. -/

/-- Whether a piece of color `c` may land on `sq`. -/
def targetOK (board : Board) (c : Color) (sq : Square) : Bool :=
  match board sq with
  | some t => t.color == c.opponent && t.kind != .king
  | none => true

theorem targetOK_iff {board : Board} {c : Color} {sq : Square} :
    targetOK board c sq = true ↔
      match board sq with
      | some t => t.color = c.opponent ∧ t.kind ≠ .king
      | none => True := by
  unfold targetOK
  cases board sq <;> simp

/-- Sliding along the rays reaches exactly the squares on a line with a clear path. -/
theorem mem_slides_iff {line : Square → Square → Bool} {dirs : List (Nat × Nat)}
    (hok : raysOK line dirs = true) (hcover : raysCover line dirs = true)
    {board : Board} {src dst : Square} :
    (dst ∈ dirs.flatMap fun d => slide board (ray src d)) ↔
      line src dst = true ∧ PathClear board src dst := by
  constructor
  · intro h
    obtain ⟨d, hd, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨pre, post, hl, hpre⟩ := mem_slide.mp hmem
    obtain ⟨hline, hbetween, -⟩ := ray_split hok hd hl
    refine ⟨hline, ?_⟩
    rw [pathClear_iff, hbetween]
    exact hpre
  · rintro ⟨hline, hclear⟩
    exact mem_slide_of_pathClear hok hcover hline hclear

/-- Moves from `src` to each of `dsts` without promotion. -/
def plain (src : Square) (dsts : List Square) : List Move :=
  dsts.map fun dst => ⟨src, dst, none⟩

theorem mem_plain {src : Square} {dsts : List Square} {m : Move} :
    m ∈ plain src dsts ↔ m.fromSq = src ∧ m.promotion = none ∧ m.toSq ∈ dsts := by
  simp only [plain, List.mem_map]
  constructor
  · rintro ⟨dst, hdst, rfl⟩
    exact ⟨rfl, rfl, hdst⟩
  · rintro ⟨rfl, hprom, hdst⟩
    refine ⟨m.toSq, hdst, ?_⟩
    cases m
    simp_all

/-- `IsCastleMove` with the three king squares tested by `fastIsAttacked`. -/
def castleB (pos : Position) (m : Move) : Bool :=
  let b := pos.board
  decide (m.promotion = none) &&
  match pos.sideToMove with
  | .white =>
    (decide ((effectiveCastling pos).whiteKingSide = true ∧
        m.fromSq = Square.e1 ∧ m.toSq = Square.g1 ∧
        b Square.f1 = none ∧ b Square.g1 = none) &&
      !fastIsAttacked b .black Square.e1 &&
      !fastIsAttacked b .black Square.f1 &&
      !fastIsAttacked b .black Square.g1) ||
    (decide ((effectiveCastling pos).whiteQueenSide = true ∧
        m.fromSq = Square.e1 ∧ m.toSq = Square.c1 ∧
        b Square.b1 = none ∧ b Square.c1 = none ∧ b Square.d1 = none) &&
      !fastIsAttacked b .black Square.e1 &&
      !fastIsAttacked b .black Square.d1 &&
      !fastIsAttacked b .black Square.c1)
  | .black =>
    (decide ((effectiveCastling pos).blackKingSide = true ∧
        m.fromSq = Square.e8 ∧ m.toSq = Square.g8 ∧
        b Square.f8 = none ∧ b Square.g8 = none) &&
      !fastIsAttacked b .white Square.e8 &&
      !fastIsAttacked b .white Square.f8 &&
      !fastIsAttacked b .white Square.g8) ||
    (decide ((effectiveCastling pos).blackQueenSide = true ∧
        m.fromSq = Square.e8 ∧ m.toSq = Square.c8 ∧
        b Square.b8 = none ∧ b Square.c8 = none ∧ b Square.d8 = none) &&
      !fastIsAttacked b .white Square.e8 &&
      !fastIsAttacked b .white Square.d8 &&
      !fastIsAttacked b .white Square.c8)

theorem castleB_iff {pos : Position} {m : Move} :
    castleB pos m = true ↔ IsCastleMove pos m := by
  unfold castleB IsCastleMove
  cases pos.sideToMove <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, fastIsAttacked_iff, and_assoc]

/-- Pseudo-legal moves of `piece` from `src`. -/
def pseudoMoves (pos : Position) (src : Square) (piece : Piece) : List Move :=
  let ok := targetOK pos.board pos.sideToMove
  match piece.kind with
  | .king =>
    plain src ((kingSquares src).filter ok) ++
      (plain src (castleDests src)).filter (castleB pos)
  | .knight => plain src ((knightSquares src).filter ok)
  | .rook => plain src ((orthoDirs.flatMap fun d => slide pos.board (ray src d)).filter ok)
  | .bishop => plain src ((diagDirs.flatMap fun d => slide pos.board (ray src d)).filter ok)
  | .queen =>
    plain src (((orthoDirs ++ diagDirs).flatMap fun d => slide pos.board (ray src d)).filter ok)
  | .pawn => (candidates pos.board src piece).filter fun m => decide (IsPseudoLegalMove pos m)

/-- A piece that is neither king nor pawn moves as it attacks. -/
theorem pseudo_iff_attacks {pos : Position} {m : Move} {piece : Piece}
    (hp : pos.board m.fromSq = some piece) (hcol : piece.color = pos.sideToMove)
    (hking : piece.kind ≠ .king) (hpawn : piece.kind ≠ .pawn) :
    IsPseudoLegalMove pos m ↔
      m.promotion = none ∧ targetOK pos.board pos.sideToMove m.toSq = true ∧
        PieceAttacks pos.board piece m.fromSq m.toSq := by
  unfold IsPseudoLegalMove
  simp only [hp, hcol, true_and, targetOK_iff]
  cases hk : piece.kind <;> simp only [hk] at hking hpawn ⊢ <;> try contradiction
  all_goals
    constructor
    · rintro ⟨-, ht, hprom, hatt⟩
      exact ⟨hprom, ht, hatt⟩
    · rintro ⟨hprom, ht, hatt⟩
      exact ⟨hatt.1, ht, hprom, hatt⟩

theorem castle_facts {pos : Position} {m : Move} (h : IsCastleMove pos m) :
    m.fromSq ≠ m.toSq ∧ pos.board m.toSq = none := by
  obtain ⟨-, h⟩ := h
  cases hc : pos.sideToMove <;> simp only [hc] at h <;>
    rcases h with ⟨-, hf, ht, h⟩ | ⟨-, hf, ht, h⟩ <;> rw [hf, ht] <;>
    first
    | exact ⟨by decide, h.2.1⟩
    | exact ⟨by decide, h.1⟩

/-- A king steps to a neighbouring square or castles. -/
theorem pseudo_king_iff {pos : Position} {m : Move} {piece : Piece}
    (hp : pos.board m.fromSq = some piece) (hcol : piece.color = pos.sideToMove)
    (hk : piece.kind = .king) :
    IsPseudoLegalMove pos m ↔
      (m.promotion = none ∧ m.toSq ∈ kingSquares m.fromSq ∧
        targetOK pos.board pos.sideToMove m.toSq = true) ∨ IsCastleMove pos m := by
  unfold IsPseudoLegalMove
  simp only [hp, hcol, true_and, hk, targetOK_iff]
  constructor
  · rintro ⟨-, ht, ⟨hprom, hatt⟩ | hcastle⟩
    · exact Or.inl ⟨hprom, mem_kingSquares.mpr (by simpa [PieceAttacks, hk] using hatt), ht⟩
    · exact Or.inr hcastle
  · rintro (⟨hprom, hmem, ht⟩ | hcastle)
    · have hgeom := mem_kingSquares.mp hmem
      exact ⟨hgeom.1, ht, Or.inl ⟨hprom, by simpa [PieceAttacks, hk] using hgeom⟩⟩
    · obtain ⟨hne, hempty⟩ := castle_facts hcastle
      exact ⟨hne, by simp [hempty], Or.inr hcastle⟩

theorem mem_pseudoMoves {pos : Position} {src : Square} {piece : Piece} {m : Move}
    (hp : pos.board src = some piece) (hcol : piece.color = pos.sideToMove) :
    m ∈ pseudoMoves pos src piece ↔ m.fromSq = src ∧ IsPseudoLegalMove pos m := by
  have plainKind : ∀ dsts : List Square, piece.kind ≠ .king → piece.kind ≠ .pawn →
      (∀ dst, dst ∈ dsts ↔ PieceAttacks pos.board piece src dst) →
      (m ∈ plain src (dsts.filter (targetOK pos.board pos.sideToMove)) ↔
        m.fromSq = src ∧ IsPseudoLegalMove pos m) := by
    intro dsts hking hpawn hdsts
    simp only [mem_plain, List.mem_filter, hdsts]
    constructor
    · rintro ⟨rfl, hprom, hatt, ht⟩
      exact ⟨rfl, (pseudo_iff_attacks hp hcol hking hpawn).mpr ⟨hprom, ht, hatt⟩⟩
    · rintro ⟨rfl, hpseudo⟩
      obtain ⟨hprom, ht, hatt⟩ := (pseudo_iff_attacks hp hcol hking hpawn).mp hpseudo
      exact ⟨rfl, hprom, hatt, ht⟩
  cases hk : piece.kind with
  | king =>
    simp only [pseudoMoves, hk, List.mem_append, mem_plain, List.mem_filter,
      castleB_iff]
    constructor
    · rintro (⟨rfl, hprom, hmem, ht⟩ | ⟨⟨rfl, -, -⟩, hcastle⟩)
      · exact ⟨rfl, (pseudo_king_iff hp hcol hk).mpr (Or.inl ⟨hprom, hmem, ht⟩)⟩
      · exact ⟨rfl, (pseudo_king_iff hp hcol hk).mpr (Or.inr hcastle)⟩
    · rintro ⟨rfl, hpseudo⟩
      rcases (pseudo_king_iff hp hcol hk).mp hpseudo with ⟨hprom, hmem, ht⟩ | hcastle
      · exact Or.inl ⟨rfl, hprom, hmem, ht⟩
      · exact Or.inr ⟨⟨rfl, hcastle.1, castle_dest hcastle⟩, hcastle⟩
  | knight =>
    simp only [pseudoMoves, hk]
    refine plainKind _ (by simp [hk]) (by simp [hk]) fun dst => ?_
    simp only [PieceAttacks, hk]
    exact mem_knightSquares
  | rook =>
    simp only [pseudoMoves, hk]
    refine plainKind _ (by simp [hk]) (by simp [hk]) fun dst => ?_
    simp only [PieceAttacks, hk]
    rw [mem_slides_iff orthoOK orthoCover, orthoLine_iff, and_assoc]
  | bishop =>
    simp only [pseudoMoves, hk]
    refine plainKind _ (by simp [hk]) (by simp [hk]) fun dst => ?_
    simp only [PieceAttacks, hk]
    rw [mem_slides_iff diagOK diagCover, diagLine_iff, and_assoc]
  | queen =>
    simp only [pseudoMoves, hk]
    refine plainKind _ (by simp [hk]) (by simp [hk]) fun dst => ?_
    simp only [PieceAttacks, hk, List.flatMap_append, List.mem_append]
    rw [mem_slides_iff orthoOK orthoCover, mem_slides_iff diagOK diagCover, orthoLine_iff,
      diagLine_iff]
    constructor
    · rintro (⟨⟨hne, hgeom⟩, hclear⟩ | ⟨⟨hne, hgeom⟩, hclear⟩)
      · exact ⟨hne, hgeom.elim Or.inl (fun h => Or.inr (Or.inl h)), hclear⟩
      · exact ⟨hne, Or.inr (Or.inr hgeom), hclear⟩
    · rintro ⟨hne, h0 | h0 | h0, hclear⟩
      · exact Or.inl ⟨⟨hne, Or.inl h0⟩, hclear⟩
      · exact Or.inl ⟨⟨hne, Or.inr h0⟩, hclear⟩
      · exact Or.inr ⟨⟨hne, h0⟩, hclear⟩
  | pawn =>
    simp only [pseudoMoves, hk, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hcand, hpseudo⟩
      exact ⟨fromSq_of_mem_candidates hcand, hpseudo⟩
    · rintro ⟨rfl, hpseudo⟩
      exact ⟨mem_candidates hpseudo hp, hpseudo⟩

/-- Legal moves of the piece, if any, that the side to move has on `src`.
    `pb` is the packed board of `pos`. -/
def movesFrom (pos : Position) (pb : PBoard) (kings : List Square) (inCheck : Bool)
    (src : Square) : List Move :=
  match pb.get src with
  | some piece =>
    if piece.color = pos.sideToMove then
      (pseudoMoves pos src piece).filter (safe pb pos.sideToMove kings inCheck piece)
    else []
  | none => []

/-- Squares holding a king of color `c`. A raw position may have several or none. -/
def kingsOf (pb : PBoard) (c : Color) : List Square :=
  Square.all.filter fun sq => isPiece (pb.get sq) c .king

/-- The legal moves of `pos`, whose packed board is `pb`. -/
def movesPacked (pos : Position) (pb : PBoard) : List Move :=
  let kings := kingsOf pb pos.sideToMove
  let inCheck := kings.any (fastIsAttacked pos.board pos.sideToMove.opponent)
  Square.all.flatMap (movesFrom pos pb kings inCheck)

theorem mem_movesPacked {pos : Position} {pb : PBoard} (h : pb.toBoard = pos.board) (m : Move) :
    m ∈ movesPacked pos pb ↔ IsLegalMove pos m := by
  have hget : ∀ sq, pb.get sq = pos.board sq := fun sq => congrArg (· sq) h
  have hkings : ∀ sq, sq ∈ kingsOf pb pos.sideToMove ↔
      pos.board sq = some ⟨pos.sideToMove, .king⟩ := by
    intro sq
    simp only [kingsOf, List.mem_filter, Square.mem_all, true_and, isPiece_iff, hget]
  have hchk : (kingsOf pb pos.sideToMove).any
      (fastIsAttacked pos.board pos.sideToMove.opponent) = true ↔
      InCheck pos.board pos.sideToMove := by
    simp only [List.any_eq_true, hkings, fastIsAttacked_iff, InCheck]
  simp only [movesPacked, List.mem_flatMap, movesFrom, hget]
  constructor
  · rintro ⟨src, -, hmem⟩
    split at hmem
    · next piece hsrc =>
      split at hmem
      · next hcol =>
        obtain ⟨hps, hsafe⟩ := List.mem_filter.mp hmem
        obtain ⟨rfl, hpseudo⟩ := (mem_pseudoMoves hsrc hcol).mp hps
        exact ⟨hpseudo, (safe_iff h hkings hchk hpseudo hsrc).mp hsafe⟩
      · simp at hmem
    · simp at hmem
  · intro hleg
    refine ⟨m.fromSq, Square.mem_all _, ?_⟩
    obtain ⟨-, -, hfrom⟩ := hleg.1
    cases hp : pos.board m.fromSq with
    | none => simp [hp] at hfrom
    | some piece =>
      simp only [hp] at hfrom
      simp only [hfrom.1, ↓reduceIte, List.mem_filter]
      exact ⟨(mem_pseudoMoves hp hfrom.1).mpr ⟨rfl, hleg.1⟩,
        (safe_iff h hkings hchk hleg.1 hp).mpr hleg.2⟩

/-! ## No move is generated twice

The destinations listed from one square are distinct, which the kernel checks
by enumerating squares. Moves from different squares differ in their origin. -/

/-- Whether no square occurs twice in the list. -/
def nodupSq : List Square → Bool
  | [] => true
  | x :: xs => !elemSq x xs && nodupSq xs

theorem nodup_of_nodupSq {l : List Square} (h : nodupSq l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupSq, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, elemSq_iff] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

/-- From every square, the destinations listed for each kind of piece are distinct.
    The eight rays are tested together, so no two of them share a square. -/
def destsNodup : Bool :=
  Square.all.all fun t =>
    nodupSq (kingSquares t ++ castleDests t) && nodupSq (knightSquares t) &&
      nodupSq ((orthoDirs ++ diagDirs).flatMap (ray t)) &&
      nodupSq (pawnDests .white t) && nodupSq (pawnDests .black t)

theorem destsNodup_true : destsNodup = true := by decide +kernel

theorem nodup_dests (t : Square) :
    (kingSquares t ++ castleDests t).Nodup ∧ (knightSquares t).Nodup ∧
      ((orthoDirs ++ diagDirs).flatMap (ray t)).Nodup ∧
      (pawnDests .white t).Nodup ∧ (pawnDests .black t).Nodup := by
  have h := destsNodup_true
  simp only [destsNodup, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h t (Square.mem_all t)
  exact ⟨nodup_of_nodupSq h1, nodup_of_nodupSq h2, nodup_of_nodupSq h3, nodup_of_nodupSq h4,
    nodup_of_nodupSq h5⟩

theorem slide_sublist (board : Board) (l : List Square) : (slide board l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons sq rest ih =>
    unfold slide
    split
    · exact List.singleton_sublist.mpr List.mem_cons_self
    · exact ih.cons₂ sq

theorem slides_sublist (board : Board) (src : Square) (dirs : List (Nat × Nat)) :
    (dirs.flatMap fun d => slide board (ray src d)).Sublist (dirs.flatMap (ray src)) := by
  induction dirs with
  | nil => exact List.Sublist.refl _
  | cons d ds ih =>
    simp only [List.flatMap_cons]
    exact (slide_sublist board _).append ih

/-- Sliding along all eight rays reaches no square twice. -/
theorem nodup_slides (board : Board) (src : Square) :
    ((orthoDirs ++ diagDirs).flatMap fun d => slide board (ray src d)).Nodup :=
  (nodup_dests src).2.2.1.sublist (slides_sublist board src _)

theorem nodup_plain {src : Square} {dsts : List Square} (h : dsts.Nodup) :
    (plain src dsts).Nodup := by
  unfold plain
  refine List.Pairwise.map _ ?_ h
  intro a b hne heq
  exact hne (congrArg Move.toSq heq)

/-- A pawn's candidates differ in their destination or in the promotion piece. -/
theorem nodup_pawn_candidates {board : Board} {src : Square} {piece : Piece}
    (hk : piece.kind = .pawn) : (candidates board src piece).Nodup := by
  simp only [candidates, hk, ↓reduceIte, dests]
  have hto : ∀ (dst : Square) (m : Move),
      m ∈ (if dst.rank = pawnPromoRank piece.color then
        PromotionPiece.all.map fun pk => (⟨src, dst, some pk⟩ : Move)
      else [⟨src, dst, none⟩]) → m.toSq = dst := by
    intro dst m hm
    split at hm
    · obtain ⟨pk, -, rfl⟩ := List.mem_map.mp hm
      rfl
    · rw [List.mem_singleton.mp hm]
  have hdests : (pawnDests piece.color src).Nodup := by
    cases piece.color
    · exact (nodup_dests src).2.2.2.1
    · exact (nodup_dests src).2.2.2.2
  apply List.pairwise_flatMap.mpr
  constructor
  · intro dst _
    split
    · have h : PromotionPiece.all.Nodup := by decide
      refine List.Pairwise.map _ ?_ h
      intro a b hne heq
      exact hne (Option.some.inj (congrArg Move.promotion heq))
    · exact List.pairwise_singleton _ _
  · refine List.Pairwise.imp ?_ hdests
    intro a b hne x hx y hy heq
    subst heq
    exact hne ((hto a x hx).symm.trans (hto b x hy))

theorem nodup_pseudoMoves (pos : Position) (src : Square) (piece : Piece) :
    (pseudoMoves pos src piece).Nodup := by
  have hrays := nodup_slides pos.board src
  rw [List.flatMap_append] at hrays
  cases hk : piece.kind with
  | king =>
    simp only [pseudoMoves, hk]
    refine List.Nodup.sublist ?_ (nodup_plain (src := src) (nodup_dests src).1)
    unfold plain
    rw [List.map_append]
    exact (List.filter_sublist.map _).append List.filter_sublist
  | knight =>
    simp only [pseudoMoves, hk]
    exact nodup_plain (List.Pairwise.filter _ (nodup_dests src).2.1)
  | rook =>
    simp only [pseudoMoves, hk]
    exact nodup_plain (List.Pairwise.filter _ (hrays.sublist (List.sublist_append_left _ _)))
  | bishop =>
    simp only [pseudoMoves, hk]
    exact nodup_plain (List.Pairwise.filter _ (hrays.sublist (List.sublist_append_right _ _)))
  | queen =>
    simp only [pseudoMoves, hk]
    exact nodup_plain (List.Pairwise.filter _ (nodup_slides pos.board src))
  | pawn =>
    simp only [pseudoMoves, hk]
    exact List.Pairwise.filter _ (nodup_pawn_candidates hk)

theorem fromSq_of_mem_pseudoMoves {pos : Position} {src : Square} {piece : Piece} {m : Move}
    (h : m ∈ pseudoMoves pos src piece) : m.fromSq = src := by
  cases hk : piece.kind <;> simp only [pseudoMoves, hk] at h
  case king =>
    rcases List.mem_append.mp h with h | h
    · exact (mem_plain.mp h).1
    · exact (mem_plain.mp (List.mem_filter.mp h).1).1
  case pawn => exact fromSq_of_mem_candidates (List.mem_filter.mp h).1
  all_goals exact (mem_plain.mp h).1

theorem nodup_movesFrom (pos : Position) (pb : PBoard) (kings : List Square) (inCheck : Bool)
    (src : Square) : (movesFrom pos pb kings inCheck src).Nodup := by
  unfold movesFrom
  split
  · split
    · exact List.Pairwise.filter _ (nodup_pseudoMoves pos src _)
    · exact List.nodup_nil
  · exact List.nodup_nil

theorem fromSq_of_mem_movesFrom {pos : Position} {pb : PBoard} {kings : List Square}
    {inCheck : Bool} {src : Square} {m : Move}
    (h : m ∈ movesFrom pos pb kings inCheck src) : m.fromSq = src := by
  unfold movesFrom at h
  split at h
  · split at h
    · exact fromSq_of_mem_pseudoMoves (List.mem_filter.mp h).1
    · simp at h
  · simp at h

/-- Each square lists its moves once, and moves from different squares differ.
    This needs no relation between `pb` and the board of `pos`. -/
theorem nodup_movesPacked (pos : Position) (pb : PBoard) : (movesPacked pos pb).Nodup := by
  unfold movesPacked
  apply List.pairwise_flatMap.mpr
  refine ⟨fun src _ => nodup_movesFrom .., List.Pairwise.imp ?_ Square.nodup_all⟩
  intro a b hne x hx y hy heq
  subst heq
  exact hne ((fromSq_of_mem_movesFrom hx).symm.trans (fromSq_of_mem_movesFrom hy))

end Fast

/-- The same board with its 64 entries stored as data, for constant-time lookups. -/
def Board.pack (b : Board) : Board := (Fast.PBoard.ofBoard b).toBoard

theorem Board.pack_eq (b : Board) : b.pack = b := Fast.PBoard.toBoard_ofBoard b

/-- The legal moves of `pos`. The board is packed once. Each piece then tries
    only the squares it can reach. -/
def fastLegalMoves (pos : Position) : List Move :=
  let pb := Fast.PBoard.ofBoard pos.board
  Fast.movesPacked { pos with board := pb.toBoard } pb

theorem mem_fastLegalMoves_iff (pos : Position) (m : Move) :
    m ∈ fastLegalMoves pos ↔ IsLegalMove pos m := by
  have hpos : ({ pos with board := (Fast.PBoard.ofBoard pos.board).toBoard } : Position) = pos := by
    rw [Fast.PBoard.toBoard_ofBoard]
  have := Fast.mem_movesPacked
    (pos := { pos with board := (Fast.PBoard.ofBoard pos.board).toBoard })
    (pb := Fast.PBoard.ofBoard pos.board) rfl m
  exact this.trans (by rw [hpos])

/-- Each move occurs at most once. With `mem_fastLegalMoves_iff`, every legal
    move, including each promotion choice, occurs exactly once. -/
theorem nodup_fastLegalMoves (pos : Position) : (fastLegalMoves pos).Nodup :=
  Fast.nodup_movesPacked _ _

/-- The fast generator returns the moves of `legalMoves`, in another order. -/
theorem fastLegalMoves_perm (pos : Position) : (fastLegalMoves pos).Perm (legalMoves pos) := by
  rw [List.perm_iff_count]
  intro m
  rw [(nodup_fastLegalMoves pos).count, (nodup_legalMoves pos).count]
  simp only [mem_fastLegalMoves_iff, mem_legalMoves_iff]

theorem length_fastLegalMoves (pos : Position) :
    (fastLegalMoves pos).length = (legalMoves pos).length :=
  (fastLegalMoves_perm pos).length_eq


/-! ## Checks on small examples -/

namespace Fast

/-- Whether both generators return the same moves, each exactly once. -/
def agrees (pos : Position) : Bool :=
  let slow := legalMoves pos
  let fast := fastLegalMoves pos
  fast.length == slow.length && slow.all fast.contains

end Fast

#guard (fastLegalMoves initialPosition).length == 20
#guard Fast.agrees initialPosition
#guard Fast.agrees (applyMove initialPosition ⟨Square.e2, Square.e4, none⟩)

end SolveChess

/-- info: 'SolveChess.fastLegalMoves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.fastLegalMoves
