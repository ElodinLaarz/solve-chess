import SolveChess.Replay

/-! # Sets of king placements as single numbers

A number below `2 ^ 4096` stands for a set of pairs of squares, one for
each king. Bit `64 * white + black` says whether the pair is in the set.
The kernel evaluates `|||`, `&&&`, `^^^` and shifts on such numbers
natively, so one operation treats all 4,096 pairs. Every operation here
comes with a proof of what it does to membership.
-/

namespace SolveChess.Cells

abbrev Kings := Color → Square

/-- Put one king somewhere else. -/
def Kings.move (K : Kings) (c : Color) (s : Square) : Kings := fun x => if x = c then s else K x

@[simp] theorem Kings.move_same (K : Kings) (c : Color) (s : Square) : K.move c s c = s := by
  simp [Kings.move]

@[simp] theorem Kings.move_other (K : Kings) (c : Color) (s : Square) :
    K.move c s c.opponent = K c.opponent := by
  cases c <;> simp [Kings.move, Color.opponent]

@[simp] theorem Kings.move_move (K : Kings) (c : Color) (s t : Square) :
    (K.move c s).move c t = K.move c t := by
  funext x; simp only [Kings.move]; split <;> rfl

@[simp] theorem Kings.move_self (K : Kings) (c : Color) : K.move c (K c) = K := by
  funext x; simp only [Kings.move]; split <;> simp_all

def index (s : Square) : Nat := 8 * s.rank.val + s.file.val

theorem index_lt (s : Square) : index s < 64 := by
  have := s.rank.isLt; have := s.file.isLt; unfold index; omega

theorem index_inj {s t : Square} (h : index s = index t) : s = t := by
  obtain ⟨⟨f, hf⟩, ⟨r, hr⟩⟩ := s
  obtain ⟨⟨g, hg⟩, ⟨q, hq⟩⟩ := t
  simp only [index] at h
  have : f = g := by omega
  have : r = q := by omega
  subst_vars; rfl

def bit (K : Kings) : Nat := 64 * index (K .white) + index (K .black)

theorem bit_lt (K : Kings) : bit K < 4096 := by
  have := index_lt (K .white); have := index_lt (K .black); unfold bit; omega

def mem (X : Nat) (K : Kings) : Bool := X.testBit (bit K)

def full : Nat := 2 ^ 4096 - 1

@[simp] theorem mem_full (K : Kings) : mem full K = true := by
  simp only [mem, full, Nat.testBit_two_pow_sub_one, bit_lt, decide_true]

@[simp] theorem mem_zero (K : Kings) : mem 0 K = false := by simp [mem]

@[simp] theorem mem_or (X Y : Nat) (K : Kings) : mem (X ||| Y) K = (mem X K || mem Y K) :=
  Nat.testBit_or ..

@[simp] theorem mem_and (X Y : Nat) (K : Kings) : mem (X &&& Y) K = (mem X K && mem Y K) :=
  Nat.testBit_and ..

/-- The pairs of `X` outside `Y`. -/
def diff (X Y : Nat) : Nat := X ^^^ (X &&& Y)

@[simp] theorem mem_diff (X Y : Nat) (K : Kings) : mem (diff X Y) K = (mem X K && !mem Y K) := by
  simp only [mem, diff, Nat.testBit_xor, Nat.testBit_and]
  cases X.testBit (bit K) <;> cases Y.testBit (bit K) <;> rfl

def sub (X Y : Nat) : Bool := Nat.beq (diff X Y) 0

theorem sub_mem {X Y : Nat} (h : sub X Y = true) {K : Kings} (hK : mem X K = true) :
    mem Y K = true := by
  have zero : diff X Y = 0 := Nat.eq_of_beq_eq_true h
  have out := mem_diff X Y K
  rw [zero, mem_zero, hK] at out
  cases hy : mem Y K <;> simp_all

/-! ## One king on a given square -/

/-- One bit in every group of 64. -/
def column : Nat := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001

theorem column_bit : ∀ n : Fin 4096, column.testBit n.val = (n.val % 64 == 0) := by decide +kernel

/-- All pairs with the king of color `c` on `s`. -/
def at_ (c : Color) (s : Square) : Nat :=
  match c with
  | .white => (2 ^ 64 - 1) <<< (64 * index s)
  | .black => column <<< index s

@[simp] theorem mem_at (c : Color) (s : Square) (K : Kings) :
    mem (at_ c s) K = decide (K c = s) := by
  have hw := index_lt (K .white)
  have hb := index_lt (K .black)
  have hs := index_lt s
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  cases c
  · simp only [mem, at_, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, bit,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => index_inj (by omega), fun h => by rw [h]; omega⟩
  · simp only [mem, at_, Nat.testBit_shiftLeft, bit, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨le, h⟩
      have := column_bit ⟨64 * index (K .white) + index (K .black) - index s, by omega⟩
      simp only at this
      rw [this] at h
      have h := beq_iff_eq.mp h
      exact index_inj (by omega)
    · intro h
      rw [h]
      refine ⟨by omega, ?_⟩
      have := column_bit ⟨64 * index (K .white) + index s - index s, by omega⟩
      simp only at this
      rw [this]
      exact beq_iff_eq.mpr (by omega)

/-- All pairs with the king of color `c` on one of the squares. -/
def on (c : Color) : List Square → Nat
  | [] => 0
  | s :: l => at_ c s ||| on c l

@[simp] theorem mem_on (c : Color) (l : List Square) (K : Kings) :
    mem (on c l) K = decide (K c ∈ l) := by
  induction l with
  | nil => simp [on]
  | cons s l ih => simp [on, ih]

/-- All pairs with either king on one of the squares. -/
def touching (l : List Square) : Nat := on .white l ||| on .black l

theorem mem_touching (l : List Square) (K : Kings) :
    mem (touching l) K = false ↔ ∀ c, K c ∉ l := by
  simp only [touching, mem_or, mem_on, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun h c => by cases c <;> simp [h], fun h => ⟨h _, h _⟩⟩

/-! ## Adjacent kings -/

def Near (s t : Square) : Prop :=
  s ≠ t ∧ (Square.fileDiff s t).natAbs ≤ 1 ∧ (Square.rankDiff s t).natAbs ≤ 1

instance (s t : Square) : Decidable (Near s t) := by unfold Near; infer_instance

theorem Near.symm {s t : Square} (h : Near s t) : Near t s := by
  obtain ⟨ne, f, r⟩ := h
  refine ⟨ne.symm, ?_, ?_⟩ <;> simp only [Square.fileDiff, Square.rankDiff] at * <;> omega

/-- The pairs of adjacent squares, and the pairs on one square. Neither
    can be the kings after a legal move. -/
def adjacent : Nat :=
  0xc0c0000000000000e0e0000000000000707000000000000038380000000000001c1c0000000000000e0e00000000000007070000000000000303000000000000c0c0c00000000000e0e0e00000000000707070000000000038383800000000001c1c1c00000000000e0e0e00000000000707070000000000030303000000000000c0c0c00000000000e0e0e00000000000707070000000000038383800000000001c1c1c00000000000e0e0e00000000000707070000000000030303000000000000c0c0c00000000000e0e0e00000000000707070000000000038383800000000001c1c1c00000000000e0e0e00000000000707070000000000030303000000000000c0c0c00000000000e0e0e00000000000707070000000000038383800000000001c1c1c00000000000e0e0e00000000000707070000000000030303000000000000c0c0c00000000000e0e0e00000000000707070000000000038383800000000001c1c1c00000000000e0e0e00000000000707070000000000030303000000000000c0c0c00000000000e0e0e00000000000707070000000000038383800000000001c1c1c00000000000e0e0e00000000000707070000000000030303000000000000c0c0000000000000e0e0000000000000707000000000000038380000000000001c1c0000000000000e0e00000000000007070000000000000303

theorem adjacent_bit : ∀ w b : Square, adjacent.testBit (64 * index w + index b) =
    decide (w = b ∨ Near w b) := by decide +kernel

theorem mem_adjacent (K : Kings) (c : Color) :
    mem adjacent K = decide (K c = K c.opponent ∨ Near (K c) (K c.opponent)) := by
  rw [mem, bit, adjacent_bit]
  cases c
  · rfl
  · exact decide_eq_decide.mpr ⟨Or.imp Eq.symm Near.symm, Or.imp Eq.symm Near.symm⟩

/-! ## One king step

Shifting by `unit c` moves that king one file, and by eight units one rank.
A mask drops the pairs whose king would leave the board. -/

def unit : Color → Nat
  | .white => 64
  | .black => 1

theorem bit_move (K : Kings) (c : Color) (s : Square) :
    bit (K.move c s) + unit c * index (K c) = bit K + unit c * index s := by
  cases c <;> simp [bit, Kings.move, unit] <;> omega

/-! The pairs whose king can step in each direction without leaving the board. -/

def east : Color → Nat
  | .white => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | .black => 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f

def west : Color → Nat
  | .white => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000
  | .black => 0xfefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefe

def north : Color → Nat
  | .white => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | .black => 0xffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff

def south : Color → Nat
  | .white => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | .black => 0xffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00

theorem east_bit : ∀ w b : Square,
    ((east .white).testBit (64 * index w + index b) = decide (w.file.val ≠ 7)) ∧
    ((east .black).testBit (64 * index w + index b) = decide (b.file.val ≠ 7)) := by decide +kernel

theorem mem_east (c : Color) (K : Kings) : mem (east c) K = decide ((K c).file.val ≠ 7) := by
  cases c
  · exact (east_bit _ _).1
  · exact (east_bit _ _).2


theorem west_bit : ∀ w b : Square,
    ((west .white).testBit (64 * index w + index b) = decide (w.file.val ≠ 0)) ∧
    ((west .black).testBit (64 * index w + index b) = decide (b.file.val ≠ 0)) := by decide +kernel

theorem mem_west (c : Color) (K : Kings) : mem (west c) K = decide ((K c).file.val ≠ 0) := by
  cases c
  · exact (west_bit _ _).1
  · exact (west_bit _ _).2

theorem west_lt (c : Color) : west c < 2 ^ 4096 := by cases c <;> decide +kernel

theorem north_bit : ∀ w b : Square,
    ((north .white).testBit (64 * index w + index b) = decide (w.rank.val ≠ 7)) ∧
    ((north .black).testBit (64 * index w + index b) = decide (b.rank.val ≠ 7)) := by decide +kernel

theorem mem_north (c : Color) (K : Kings) : mem (north c) K = decide ((K c).rank.val ≠ 7) := by
  cases c
  · exact (north_bit _ _).1
  · exact (north_bit _ _).2


theorem south_bit : ∀ w b : Square,
    ((south .white).testBit (64 * index w + index b) = decide (w.rank.val ≠ 0)) ∧
    ((south .black).testBit (64 * index w + index b) = decide (b.rank.val ≠ 0)) := by decide +kernel

theorem mem_south (c : Color) (K : Kings) : mem (south c) K = decide ((K c).rank.val ≠ 0) := by
  cases c
  · exact (south_bit _ _).1
  · exact (south_bit _ _).2

theorem south_lt (c : Color) : south c < 2 ^ 4096 := by cases c <;> decide +kernel

/-- The pair a bit stands for. -/
def pair (n : Nat) (h : n < 4096) : Kings := fun
  | .white => ⟨⟨n / 64 % 8, by omega⟩, ⟨n / 512, by omega⟩⟩
  | .black => ⟨⟨n % 8, by omega⟩, ⟨n / 8 % 8, by omega⟩⟩

theorem bit_pair (n : Nat) (h : n < 4096) : bit (pair n h) = n := by
  simp only [bit, pair, index]; omega

theorem mem_shl {X M d : Nat} (K : Kings) :
    mem ((X &&& M) <<< d) K = true ↔
      ∃ J, mem X J = true ∧ mem M J = true ∧ bit J + d = bit K := by
  simp only [mem, Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨le, hx, hm⟩
    have lt : bit K - d < 4096 := by have := bit_lt K; omega
    exact ⟨pair _ lt, by rw [bit_pair]; exact hx, by rw [bit_pair]; exact hm,
      by rw [bit_pair]; omega⟩
  · rintro ⟨J, hx, hm, eq⟩
    have : bit K - d = bit J := by omega
    rw [this]
    exact ⟨by omega, hx, hm⟩

theorem lt_of_testBit {M e n : Nat} (small : M < 2 ^ e) (h : M.testBit n = true) : n < e := by
  apply Nat.lt_of_not_le
  intro le
  have big : M < 2 ^ n := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) le)
  rw [Nat.testBit_lt_two_pow big] at h
  contradiction

/-- A mask with no high bits keeps stray ones out of the shifted set. -/
theorem mem_shr {X M d : Nat} (small : ∀ n, M.testBit n = true → n < 4096) (K : Kings) :
    mem ((X &&& M) >>> d) K = true ↔
      ∃ J, mem X J = true ∧ mem M J = true ∧ bit J = bit K + d := by
  simp only [mem, Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨hx, hm⟩
    have lt : d + bit K < 4096 := small _ hm
    exact ⟨pair _ lt, by rw [bit_pair]; exact hx, by rw [bit_pair]; exact hm,
      by rw [bit_pair]; omega⟩
  · rintro ⟨J, hx, hm, eq⟩
    have : d + bit K = bit J := by omega
    rw [this]
    exact ⟨hx, hm⟩

/-- Two pairs that differ in the king of color `c` alone. -/
theorem move_of_index {J K : Kings} {c : Color}
    (h : index (J c.opponent) = index (K c.opponent)) : J = K.move c (J c) := by
  funext x
  have := index_inj h
  cases c <;> cases x <;> simp_all [Kings.move, Color.opponent]

/-- One step for the king of color `c` along a rank, then along a file. -/
def side (c : Color) (X : Nat) : Nat :=
  ((X &&& east c) <<< unit c) ||| ((X &&& west c) >>> unit c)

def rise (c : Color) (X : Nat) : Nat :=
  ((X &&& north c) <<< (8 * unit c)) ||| ((X &&& south c) >>> (8 * unit c))

theorem mem_side (c : Color) (X : Nat) (K : Kings) :
    mem (side c X) K = true ↔ ∃ s : Square, mem X (K.move c s) = true ∧
      s.rank.val = (K c).rank.val ∧
      (s.file.val + 1 = (K c).file.val ∨ s.file.val = (K c).file.val + 1) := by
  rw [side, mem_or, Bool.or_eq_true, mem_shl, mem_shr (fun _ => lt_of_testBit (west_lt c))]
  constructor
  · rintro (⟨J, hx, hm, eq⟩ | ⟨J, hx, hm, eq⟩)
    all_goals
      first | rw [mem_east] at hm | rw [mem_west] at hm
      have hm := of_decide_eq_true hm
      have a := (J c).file.isLt
      have b := (J c).rank.isLt
      have a' := (K c).file.isLt
      have b' := (K c).rank.isLt
      have j := index_lt (J c.opponent)
      have k := index_lt (K c.opponent)
      have same : index (J c.opponent) = index (K c.opponent) := by
        cases c <;> simp only [bit, unit, Color.opponent, index] at * <;> omega
      refine ⟨J c, by rw [← move_of_index same]; exact hx, ?_, ?_⟩ <;>
        cases c <;> simp only [bit, unit, Color.opponent, index] at * <;> omega
  · rintro ⟨s, hx, hr, hf | hf⟩
    · refine .inl ⟨_, hx, ?_, ?_⟩
      · rw [mem_east, Kings.move_same]
        exact decide_eq_true (by have := (K c).file.isLt; omega)
      · have := bit_move K c s
        cases c <;> simp only [unit, index] at * <;> omega
    · refine .inr ⟨_, hx, ?_, ?_⟩
      · rw [mem_west, Kings.move_same]
        exact decide_eq_true (by omega)
      · have := bit_move K c s
        cases c <;> simp only [unit, index] at * <;> omega

theorem mem_rise (c : Color) (X : Nat) (K : Kings) :
    mem (rise c X) K = true ↔ ∃ s : Square, mem X (K.move c s) = true ∧
      s.file.val = (K c).file.val ∧
      (s.rank.val + 1 = (K c).rank.val ∨ s.rank.val = (K c).rank.val + 1) := by
  rw [rise, mem_or, Bool.or_eq_true, mem_shl, mem_shr (fun _ => lt_of_testBit (south_lt c))]
  constructor
  · rintro (⟨J, hx, hm, eq⟩ | ⟨J, hx, hm, eq⟩)
    all_goals
      first | rw [mem_north] at hm | rw [mem_south] at hm
      have hm := of_decide_eq_true hm
      have a := (J c).file.isLt
      have b := (J c).rank.isLt
      have a' := (K c).file.isLt
      have b' := (K c).rank.isLt
      have j := index_lt (J c.opponent)
      have k := index_lt (K c.opponent)
      have same : index (J c.opponent) = index (K c.opponent) := by
        cases c <;> simp only [bit, unit, Color.opponent, index] at * <;> omega
      refine ⟨J c, by rw [← move_of_index same]; exact hx, ?_, ?_⟩ <;>
        cases c <;> simp only [bit, unit, Color.opponent, index] at * <;> omega
  · rintro ⟨s, hx, hr, hf | hf⟩
    · refine .inl ⟨_, hx, ?_, ?_⟩
      · rw [mem_north, Kings.move_same]
        exact decide_eq_true (by have := (K c).rank.isLt; omega)
      · have := bit_move K c s
        cases c <;> simp only [unit, index] at * <;> omega
    · refine .inr ⟨_, hx, ?_, ?_⟩
      · rw [mem_south, Kings.move_same]
        exact decide_eq_true (by omega)
      · have := bit_move K c s
        cases c <;> simp only [unit, index] at * <;> omega

/-- Every pair one king step away from a pair in `X`. -/
def around (c : Color) (X : Nat) : Nat :=
  let h := side c X
  h ||| rise c (X ||| h)

/-- **All king moves at once.** A pair is around `X` exactly when the king
    of color `c` came from a neighboring square of a pair in `X`. The
    relation is symmetric, so this also finds the pairs that can step
    into `X`. -/
theorem mem_around (c : Color) (X : Nat) (K : Kings) :
    mem (around c X) K = true ↔ ∃ s, Near s (K c) ∧ mem X (K.move c s) = true := by
  simp only [around, mem_or, Bool.or_eq_true, mem_side, mem_rise, Kings.move_move,
    Kings.move_same]
  constructor
  · rintro (⟨s, hx, r, f⟩ | ⟨s, hx | ⟨t, hx, r', f'⟩, f, r⟩)
    · refine ⟨s, ⟨?_, ?_, ?_⟩, hx⟩
      · intro e; rw [e] at f; omega
      all_goals simp only [Square.fileDiff, Square.rankDiff]; omega
    · refine ⟨s, ⟨?_, ?_, ?_⟩, hx⟩
      · intro e; rw [e] at r; omega
      all_goals simp only [Square.fileDiff, Square.rankDiff]; omega
    · refine ⟨t, ⟨?_, ?_, ?_⟩, hx⟩
      · intro e; rw [e] at r'; omega
      all_goals simp only [Square.fileDiff, Square.rankDiff]; omega
  · rintro ⟨s, ⟨ne, f, r⟩, hx⟩
    simp only [Square.fileDiff, Square.rankDiff] at f r
    by_cases hr : s.rank.val = (K c).rank.val
    · refine .inl ⟨s, hx, hr, ?_⟩
      have : s.file.val ≠ (K c).file.val := fun hf => ne (index_inj (by simp [index, hr, hf]))
      omega
    · refine .inr ⟨⟨(K c).file, s.rank⟩, ?_, rfl, by dsimp only; omega⟩
      by_cases hf : s.file.val = (K c).file.val
      · left
        have : (⟨(K c).file, s.rank⟩ : Square) = s := index_inj (by simp [index, hf])
        rw [this]; exact hx
      · exact .inr ⟨s, hx, rfl, by dsimp only; omega⟩

end SolveChess.Cells
