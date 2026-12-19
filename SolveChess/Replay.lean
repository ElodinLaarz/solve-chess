import SolveChess.Exact
import SolveChess.FastMoves

/-! # Certificates the kernel can replay

A certificate from `lake exe endings` lists positions with bounds. Here
each position is one number and the table is a search tree over those
numbers. The kernel compares numbers natively, so a lookup costs a few
steps per level and never walks a list.

Nothing about the tree is trusted. `Tree.find` may miss a key or return a
bound from the wrong place. The entry check decodes each stored number to
a position, encodes that position again and tests the local condition
with the bounds the tree returns. `keyCode_inj` shows that two keys with
one number are the same key, so a bound the tree returns for a position
was checked at that position.

The local conditions are tested with `fastLegalMoves` and `fastInCheck`.
`lowerB_sound` and `upperB_sound` connect the tests to `LowerOK` and
`UpperOK`, so every theorem about bounds applies to an accepted tree.
-/

namespace SolveChess.Replay

open Bounds Frozen

/-! ## Position keys as numbers -/

/-- One hexadecimal digit per square. -/
def pieceDigit : Option Piece → Nat
  | none => 0
  | some ⟨.white, .king⟩ => 1
  | some ⟨.white, .queen⟩ => 2
  | some ⟨.white, .rook⟩ => 3
  | some ⟨.white, .bishop⟩ => 4
  | some ⟨.white, .knight⟩ => 5
  | some ⟨.white, .pawn⟩ => 6
  | some ⟨.black, .king⟩ => 7
  | some ⟨.black, .queen⟩ => 8
  | some ⟨.black, .rook⟩ => 9
  | some ⟨.black, .bishop⟩ => 10
  | some ⟨.black, .knight⟩ => 11
  | some ⟨.black, .pawn⟩ => 12

theorem pieceDigit_lt (o : Option Piece) : pieceDigit o < 16 := by
  rcases o with _ | ⟨_ | _, _ | _ | _ | _ | _ | _⟩ <;> decide

theorem pieceDigit_inj {a b : Option Piece} (h : pieceDigit a = pieceDigit b) : a = b := by
  rcases a with _ | ⟨_ | _, _ | _ | _ | _ | _ | _⟩ <;>
    rcases b with _ | ⟨_ | _, _ | _ | _ | _ | _ | _⟩ <;>
    first | rfl | exact absurd h (by decide)

/-- The board in base 16, with a1 as the lowest digit. -/
def boardCode (b : Board) : Nat :=
  Square.all.foldr (fun sq acc => pieceDigit (b sq) + 16 * acc) 0

theorem boardCode_inj {a b : Board} (h : boardCode a = boardCode b) : a = b := by
  have digits : ∀ l : List Square,
      l.foldr (fun sq acc => pieceDigit (a sq) + 16 * acc) 0 =
        l.foldr (fun sq acc => pieceDigit (b sq) + 16 * acc) 0 →
      ∀ sq ∈ l, pieceDigit (a sq) = pieceDigit (b sq) := by
    intro l
    induction l with
    | nil => intro _ sq hs; cases hs
    | cons x l ih =>
      intro eq sq hs
      simp only [List.foldr_cons] at eq
      have ha := pieceDigit_lt (a x)
      have hb := pieceDigit_lt (b x)
      rcases List.mem_cons.mp hs with rfl | rest
      · omega
      · exact ih (by omega) sq rest
  exact Board.ext fun sq => pieceDigit_inj (digits Square.all h sq (Square.mem_all sq))

def turnCode : Color → Nat
  | .white => 0
  | .black => 1

def rightsCode (r : CastlingRights) : Nat :=
  r.whiteKingSide.toNat + 2 * r.whiteQueenSide.toNat + 4 * r.blackKingSide.toNat +
    8 * r.blackQueenSide.toNat

def epCode : Option Square → Nat
  | none => 0
  | some sq => 1 + (sq.rank.val * 8 + sq.file.val)

theorem turnCode_lt (c : Color) : turnCode c < 2 := by cases c <;> decide

theorem turnCode_inj {a b : Color} (h : turnCode a = turnCode b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem rightsCode_lt (r : CastlingRights) : rightsCode r < 16 := by
  rcases r with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

theorem rightsCode_inj {a b : CastlingRights} (h : rightsCode a = rightsCode b) : a = b := by
  rcases a with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
    first | rfl | exact absurd h (by decide)

theorem epCode_lt (e : Option Square) : epCode e < 65 := by
  rcases e with _ | ⟨f, r⟩
  · decide
  · have := f.isLt
    have := r.isLt
    simp only [epCode]
    omega

theorem epCode_inj {a b : Option Square} (h : epCode a = epCode b) : a = b := by
  rcases a with _ | ⟨fa, ra⟩ <;> rcases b with _ | ⟨fb, rb⟩
  · rfl
  · simp only [epCode] at h
    omega
  · simp only [epCode] at h
    omega
  · simp only [epCode] at h
    have := fa.isLt
    have := fb.isLt
    have file : fa = fb := Fin.ext (by omega)
    have rank : ra = rb := Fin.ext (by omega)
    rw [file, rank]

/-- The whole repetition key as one number. The turn, the castling rights
    and the en passant square fill the low twelve bits. -/
def keyCode (k : PositionKey) : Nat :=
  turnCode k.sideToMove + 2 * rightsCode k.castling + 32 * epCode k.effectiveEnPassant +
    4096 * boardCode k.board

theorem keyCode_inj {a b : PositionKey} (h : keyCode a = keyCode b) : a = b := by
  obtain ⟨ba, sa, ra, ea⟩ := a
  obtain ⟨bb, sb, rb, eb⟩ := b
  simp only [keyCode] at h
  have := turnCode_lt sa
  have := turnCode_lt sb
  have := rightsCode_lt ra
  have := rightsCode_lt rb
  have := epCode_lt ea
  have := epCode_lt eb
  have board : ba = bb := boardCode_inj (by omega)
  have side : sa = sb := turnCode_inj (by omega)
  have rights : ra = rb := rightsCode_inj (by omega)
  have target : ea = eb := epCode_inj (by omega)
  rw [board, side, rights, target]

/-! ## From a number back to a position

Decoding needs no proof. The entry check encodes the decoded position
again and compares the two numbers. -/

def digitPiece : Nat → Option Piece
  | 1 => some ⟨.white, .king⟩
  | 2 => some ⟨.white, .queen⟩
  | 3 => some ⟨.white, .rook⟩
  | 4 => some ⟨.white, .bishop⟩
  | 5 => some ⟨.white, .knight⟩
  | 6 => some ⟨.white, .pawn⟩
  | 7 => some ⟨.black, .king⟩
  | 8 => some ⟨.black, .queen⟩
  | 9 => some ⟨.black, .rook⟩
  | 10 => some ⟨.black, .bishop⟩
  | 11 => some ⟨.black, .knight⟩
  | 12 => some ⟨.black, .pawn⟩
  | _ => none

def epOf (n : Nat) : Option Square :=
  if n = 0 then none
  else some ⟨⟨(n - 1) % 8, Nat.mod_lt _ (by decide)⟩, ⟨(n - 1) / 8 % 8, Nat.mod_lt _ (by decide)⟩⟩

/-- The position a number stands for. Each square is read from the number
    by one shift, so the kernel never builds the board. -/
def decode (n : Nat) : Position where
  board := Board.mk fun sq => digitPiece ((n / 4096) >>> (4 * (sq.rank.val * 8 + sq.file.val)) % 16)
  sideToMove := if n % 2 = 0 then .white else .black
  castling := ⟨n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1, n / 16 % 2 == 1⟩
  enPassant := epOf (n % 4096 / 32)

/-- The number of a position's key. -/
def code (p : Position) : Nat := keyCode (positionKey p)

/-! ## The local conditions as Boolean tests -/

/-- Whether `c` has mated in `q`. The cheap tests come first. -/
def mateB (c : Color) (q : Position) : Bool :=
  decide (q.sideToMove.opponent = c) && Fast.fastInCheck q.board q.sideToMove &&
    (fastLegalMoves q).isEmpty

theorem no_moves {p : Position} (empty : (fastLegalMoves p).isEmpty = true) : ¬ HasLegalMove p := by
  rintro ⟨m, hm⟩
  have mem := (mem_fastLegalMoves_iff p m).mpr hm
  rw [List.isEmpty_iff.mp empty] at mem
  cases mem

theorem some_move {p : Position} (full : ¬ (fastLegalMoves p).isEmpty = true) : HasLegalMove p := by
  cases hm : fastLegalMoves p with
  | nil => simp [hm] at full
  | cons m _ => exact ⟨m, (mem_fastLegalMoves_iff p m).mp (by simp [hm])⟩

theorem mateB_iff {c : Color} {q : Position} : mateB c q = true ↔ Mate c q := by
  simp only [mateB, Bool.and_eq_true, decide_eq_true_eq, Fast.fastInCheck_iff]
  constructor
  · rintro ⟨⟨side, check⟩, empty⟩
    exact ⟨⟨check, no_moves empty⟩, side⟩
  · rintro ⟨⟨check, none⟩, side⟩
    refine ⟨⟨side, check⟩, ?_⟩
    apply Classical.byContradiction
    intro full
    exact none (some_move full)

/-- The move keeps the lower bound `lo p`. -/
def keepsB (c : Color) (lo : Lower) (p : Position) (m : Move) : Bool :=
  (if resetsHalfMoveClock p m then decide (0 < lo (applyMove p m))
    else decide (lo p < lo (applyMove p m)) && decide (lo p ≤ 99)) || mateB c (applyMove p m)

theorem keepsB_sound {c : Color} {lo : Lower} {p : Position} {m : Move}
    (h : keepsB c lo p m = true) : Keeps noKeys c lo p m := by
  unfold keepsB at h
  rcases (Bool.or_eq_true _ _).mp h with rest | mate
  · refine .inl ⟨rfl, ?_⟩
    by_cases reset : resetsHalfMoveClock p m = true
    · rw [if_pos reset] at rest ⊢
      exact of_decide_eq_true rest
    · rw [if_neg reset] at rest ⊢
      have both := (Bool.and_eq_true _ _).mp rest
      exact ⟨of_decide_eq_true both.1, of_decide_eq_true both.2⟩
  · exact .inr (mateB_iff.mp mate)

/-- The local condition for a lower bound, with one list of legal moves. -/
def lowerB (c : Color) (lo : Lower) (p : Position) : Bool :=
  lo p == 0 ||
    if (fastLegalMoves p).isEmpty then
      decide (p.sideToMove.opponent = c) && Fast.fastInCheck p.board p.sideToMove
    else
      decide (lo p ≤ 150) && (decide (p.sideToMove = c) || decide (lo p ≤ 100)) &&
        !decide (OnlyNonAdjacentKings p.board) &&
        if p.sideToMove = c then (fastLegalMoves p).any (keepsB c lo p)
        else (fastLegalMoves p).all (keepsB c lo p)

theorem lowerB_sound {c : Color} {lo : Lower} {p : Position} (h : lowerB c lo p = true) :
    LowerOK noKeys c lo p := by
  unfold lowerB at h
  rcases (Bool.or_eq_true _ _).mp h with zero | rest
  · exact .inl (by simpa using zero)
  by_cases empty : (fastLegalMoves p).isEmpty = true
  · rw [if_pos empty] at rest
    have both := (Bool.and_eq_true _ _).mp rest
    exact .inr (.inl ⟨⟨Fast.fastInCheck_iff.mp both.2, no_moves empty⟩, of_decide_eq_true both.1⟩)
  · rw [if_neg empty] at rest
    obtain ⟨front, moves⟩ := (Bool.and_eq_true _ _).mp rest
    obtain ⟨front, bare⟩ := (Bool.and_eq_true _ _).mp front
    obtain ⟨small, turn⟩ := (Bool.and_eq_true _ _).mp front
    have turn' : p.sideToMove = c ∨ lo p ≤ 100 :=
      ((Bool.or_eq_true _ _).mp turn).imp of_decide_eq_true of_decide_eq_true
    have bare' : ¬ OnlyNonAdjacentKings p.board := by
      intro kings
      rw [decide_eq_true kings] at bare
      cases bare
    refine .inr (.inr ⟨of_decide_eq_true small, turn', some_move empty, bare', ?_⟩)
    by_cases side : p.sideToMove = c
    · rw [if_pos side] at moves ⊢
      obtain ⟨m, hm, yes⟩ := List.any_eq_true.mp moves
      exact ⟨m, (mem_fastLegalMoves_iff p m).mp hm, keepsB_sound yes⟩
    · rw [if_neg side] at moves ⊢
      intro m hm
      exact keepsB_sound (List.all_eq_true.mp moves m ((mem_fastLegalMoves_iff p m).mpr hm))

/-- The move stops a win from the upper bound `hi p`. -/
def stopsB (c : Color) (hi : Upper) (p : Position) (m : Move) : Bool :=
  (if resetsHalfMoveClock p m then hi (applyMove p m) == 0
    else decide (99 ≤ hi p) || decide (hi (applyMove p m) ≤ hi p + 1)) && !mateB c (applyMove p m)

theorem stopsB_sound {c : Color} {hi : Upper} {p : Position} {m : Move}
    (h : stopsB c hi p m = true) : Stops noKeys c hi p m := by
  unfold stopsB at h
  obtain ⟨rest, alive⟩ := (Bool.and_eq_true _ _).mp h
  have alive' : ¬ Mate c (applyMove p m) := by
    intro mate
    rw [mateB_iff.mpr mate] at alive
    cases alive
  refine ⟨.inr ?_, alive'⟩
  by_cases reset : resetsHalfMoveClock p m = true
  · rw [if_pos reset] at rest ⊢
    simpa using rest
  · rw [if_neg reset] at rest ⊢
    exact ((Bool.or_eq_true _ _).mp rest).imp of_decide_eq_true of_decide_eq_true

/-- The local condition for an upper bound, with one list of legal moves. -/
def upperB (c : Color) (hi : Upper) (p : Position) : Bool :=
  decide (150 ≤ hi p) || (decide (p.sideToMove ≠ c) && decide (100 ≤ hi p)) ||
    (fastLegalMoves p).isEmpty || decide (OnlyNonAdjacentKings p.board) ||
    if p.sideToMove = c then (fastLegalMoves p).all (stopsB c hi p)
    else (fastLegalMoves p).any (stopsB c hi p)

theorem upperB_sound {c : Color} {hi : Upper} {p : Position} (h : upperB c hi p = true) :
    UpperOK noKeys c hi p := by
  unfold upperB at h
  rcases (Bool.or_eq_true _ _).mp h with front | moves
  · rcases (Bool.or_eq_true _ _).mp front with front | bare
    · rcases (Bool.or_eq_true _ _).mp front with front | empty
      · rcases (Bool.or_eq_true _ _).mp front with big | claim
        · exact .inl (of_decide_eq_true big)
        · have both := (Bool.and_eq_true _ _).mp claim
          exact .inr (.inl ⟨of_decide_eq_true both.1, of_decide_eq_true both.2⟩)
      · exact .inr (.inr (.inl (no_moves empty)))
    · exact .inr (.inr (.inr (.inl (of_decide_eq_true bare))))
  · refine .inr (.inr (.inr (.inr ?_)))
    by_cases side : p.sideToMove = c
    · rw [if_pos side] at moves ⊢
      intro m hm
      exact stopsB_sound (List.all_eq_true.mp moves m ((mem_fastLegalMoves_iff p m).mpr hm))
    · rw [if_neg side] at moves ⊢
      obtain ⟨m, hm, yes⟩ := List.any_eq_true.mp moves
      exact ⟨m, (mem_fastLegalMoves_iff p m).mp hm, stopsB_sound yes⟩

/-! ## A search tree of bounds -/

/-- Bounds by key number. The order of the numbers is not checked. A tree
    out of order only hides entries from `find`. -/
inductive Tree where
  | leaf
  | node (left : Tree) (key bound : Nat) (right : Tree)

namespace Tree

def find : Tree → Nat → Option Nat
  | leaf, _ => none
  | node l k v r, x =>
    bif Nat.ble k x then (bif Nat.ble x k then some v else r.find x) else l.find x

def toList : Tree → List (Nat × Nat)
  | leaf => []
  | node l k v r => l.toList ++ (k, v) :: r.toList

/-- Test every stored entry. -/
def all (f : Nat → Nat → Bool) : Tree → Bool
  | leaf => true
  | node l k v r => l.all f && f k v && r.all f

def size : Tree → Nat
  | leaf => 0
  | node l _ _ r => l.size + 1 + r.size

/-- Add an entry in order. A key that is already present keeps its bound.
    This builds small trees for examples. An exported tree is written out
    in full. -/
def insert (k v : Nat) : Tree → Tree
  | leaf => node leaf k v leaf
  | node l k' v' r =>
    bif Nat.ble k' k then (bif Nat.ble k k' then node l k' v' r else node l k' v' (r.insert k v))
    else node (l.insert k v) k' v' r

def ofList (entries : List (Nat × Nat)) : Tree :=
  entries.foldl (fun t kv => t.insert kv.1 kv.2) leaf

theorem find_mem {t : Tree} {x v : Nat} (h : t.find x = some v) : (x, v) ∈ t.toList := by
  induction t with
  | leaf => cases h
  | node l k w r ihl ihr =>
    simp only [toList, List.mem_append, List.mem_cons]
    unfold find at h
    cases low : Nat.ble k x with
    | false =>
      rw [low] at h
      exact .inl (ihl h)
    | true =>
      rw [low] at h
      cases high : Nat.ble x k with
      | false =>
        rw [high] at h
        exact .inr (.inr (ihr h))
      | true =>
        rw [high] at h
        have same : x = k := Nat.le_antisymm (Nat.le_of_ble_eq_true high) (Nat.le_of_ble_eq_true low)
        cases h
        exact .inr (.inl (by rw [same]))

theorem all_spec {f : Nat → Nat → Bool} {t : Tree} (h : t.all f = true) :
    ∀ kv ∈ t.toList, f kv.1 kv.2 = true := by
  induction t with
  | leaf => intro kv hk; cases hk
  | node l k v r ihl ihr =>
    unfold all at h
    obtain ⟨front, right⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨left, here⟩ := (Bool.and_eq_true _ _).mp front
    intro kv hk
    simp only [toList, List.mem_append, List.mem_cons] at hk
    rcases hk with hl | rfl | hr
    · exact ihl left kv hl
    · exact here
    · exact ihr right kv hr

/-- Join the checks of two subtrees and the entry between them. A large
    tree is checked in pieces, each by its own theorem. -/
theorem all_node {f : Nat → Nat → Bool} {l r : Tree} {k v : Nat} (left : l.all f = true)
    (here : f k v = true) (right : r.all f = true) : (node l k v r).all f = true := by
  unfold all
  rw [left, here, right]
  rfl

/-- Read the tree as lower bounds. A missing key claims nothing. -/
def lower (t : Tree) : Lower := fun p => (t.find (code p)).getD 0

/-- Read the tree as upper bounds beside a rule. A missing key leaves the
    rule alone. The rule is not consulted where the tree already gives zero. -/
def upper (t : Tree) (rule : Upper) : Upper := fun p =>
  match (t.find (code p)).getD 150 with
  | 0 => 0
  | v + 1 => min (v + 1) (rule p)

theorem upper_eq (t : Tree) (rule : Upper) (p : Position) :
    t.upper rule p = min ((t.find (code p)).getD 150) (rule p) := by
  unfold upper
  split <;> rename_i eq <;> rw [eq]
  exact (Nat.zero_min _).symm

theorem lower_respects (t : Tree) : Respects t.lower :=
  fun p q eq => by simp only [lower, code, eq]

theorem upper_respects (t : Tree) {rule : Upper} (r : Respects rule) : Respects (t.upper rule) :=
  fun p q eq => by simp only [upper_eq, code, eq, r p q eq]

/-- Check one stored entry as a lower bound. The number must be the code
    of the position it decodes to. -/
def lowerEntry (c : Color) (t : Tree) (k _v : Nat) : Bool :=
  Nat.beq (code (decode k)) k && lowerB c t.lower (decode k)

/-- Check one stored entry as an upper bound beside a rule. -/
def upperEntry (c : Color) (rule : Upper) (t : Tree) (k _v : Nat) : Bool :=
  Nat.beq (code (decode k)) k && upperB c (t.upper rule) (decode k)

/-- A tree whose entries all pass gives valid lower bounds everywhere. -/
theorem lower_ok {c : Color} {t : Tree} (h : t.all (lowerEntry c t) = true) (p : Position) :
    LowerOK noKeys c t.lower p := by
  cases found : t.find (code p) with
  | none => exact .inl (by simp only [lower, found, Option.getD_none])
  | some v =>
    have pass := all_spec h _ (find_mem found)
    obtain ⟨same, ok⟩ := (Bool.and_eq_true _ _).mp pass
    have key : positionKey (decode (code p)) = positionKey p :=
      keyCode_inj (Nat.eq_of_beq_eq_true same)
    exact (lowerOK_congr t.lower_respects key).mp (lowerB_sound ok)

/-- A tree whose entries all pass beside a valid rule gives valid upper
    bounds everywhere. -/
theorem upper_ok {c : Color} {t : Tree} {rule : Upper} (rule_ok : ∀ p, UpperOK noKeys c rule p)
    (r : Respects rule) (h : t.all (upperEntry c rule t) = true) (p : Position) :
    UpperOK noKeys c (t.upper rule) p := by
  have le (q : Position) : t.upper rule q ≤ rule q := by
    rw [upper_eq]
    exact Nat.min_le_right _ _
  by_cases low : rule p ≤ (t.find (code p)).getD 150
  · exact upperOK_mono (by rw [upper_eq]; exact Nat.min_eq_right low) le (rule_ok p)
  · cases found : t.find (code p) with
    | none =>
      left
      rw [upper_eq, found]
      rw [found] at low
      simp only [Option.getD_none] at low ⊢
      omega
    | some v =>
      have pass := all_spec h _ (find_mem found)
      obtain ⟨same, ok⟩ := (Bool.and_eq_true _ _).mp pass
      have key : positionKey (decode (code p)) = positionKey p :=
        keyCode_inj (Nat.eq_of_beq_eq_true same)
      exact (upperOK_congr (t.upper_respects r) key).mp (upperB_sound ok)

end Tree

/-- A rule that claims nothing, for a tree that stands alone. -/
def noRule : Upper := fun _ => 150

theorem noRule_ok (c : Color) (p : Position) : UpperOK noKeys c noRule p := .inl (Nat.le_refl _)

theorem noRule_respects : Respects noRule := fun _ _ _ => rfl

end SolveChess.Replay

/-- info: 'SolveChess.Replay.Tree.lowerEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Replay.Tree.lowerEntry

/-- info: 'SolveChess.Replay.Tree.upperEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Replay.Tree.upperEntry
