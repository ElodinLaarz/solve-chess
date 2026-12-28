import SolveChess.Replay

/-! # Certifying a benchmark position and its history

A row gives a line of moves from the opening and a cooperative line from
its target to checkmate. Accepting both proves that the target can be
reached by legal play and that the game is still going there. The second
line says nothing about who should win.

`prefixOK`, `matePath` and their soundness proofs follow
`OpeningCertificate` in PR 18. This version uses `fastLegalMoves` and
number codes so that the kernel can evaluate it.
-/

namespace SolveChess.Regions

open Replay

def legal (p : Position) (m : Move) : Bool := (fastLegalMoves p).contains m

theorem legal_iff {p : Position} {m : Move} : legal p m = true ↔ IsLegalMove p m := by
  simp [legal, mem_fastLegalMoves_iff]

/-- Every move is legal and is played before the 75-move limit. -/
def prefixOK : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms => decide (s.halfMoveClock < 150) && legal s.position m &&
      prefixOK (stepState s m) ms

/-- No key has occurred five times. Codes are compared in place of keys. -/
def fewB (s : GameState) : Bool :=
  let codes := s.history.map keyCode
  codes.all fun k => decide (codes.count k < 5)

theorem fewB_sound {s : GameState} (h : fewB s = true) (x : PositionKey) :
    s.history.count x < 5 := by
  by_cases mem : x ∈ s.history
  · have h := List.all_eq_true.mp h (keyCode x) (List.mem_map_of_mem mem)
    exact Nat.lt_of_le_of_lt List.count_le_count_map (of_decide_eq_true h)
  · rw [List.count_eq_zero_of_not_mem mem]
    decide

/-- A legal line that ends in checkmate. -/
def matePath : Position → List Move → Bool
  | p, [] => mateB p.sideToMove.opponent p
  | p, m :: ms => legal p m && matePath (applyMove p m) ms

theorem live_of_path {p : Position} {ms : List Move} (h : matePath p ms = true) :
    ¬ IsDeadPosition p := by
  suffices ∃ q, LegalReachable p q ∧ IsCheckmate q from fun dead => dead this
  induction ms generalizing p with
  | nil => exact ⟨p, .refl _, (mateB_iff.mp h).1⟩
  | cons m ms ih =>
    obtain ⟨leg, tail⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨q, line, mate⟩ := ih tail
    exact ⟨q, .step m (legal_iff.mp leg) line, mate⟩

private theorem back {s : GameState} {ms : List Move} (ok : prefixOK s ms = true)
    (few : ∀ x, (ms.foldl stepState s).history.count x < 5)
    (live : ¬ IsDeadPosition (ms.foldl stepState s).position) :
    LegalLine s ms ∧ ¬ IsDeadPosition s.position ∧ ∀ x, s.history.count x < 5 := by
  induction ms generalizing s with
  | nil => exact ⟨trivial, live, few⟩
  | cons m ms ih =>
    simp only [prefixOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨line, alive, counts⟩ := ih ok.2 few live
    have prev (x) : s.history.count x < 5 := by
      have h := counts x
      simp only [stepState, List.count_cons] at h
      omega
    have leg := legal_iff.mp ok.1.2
    have ongoing := Ongoing.of_legalMove (s := s) (m := m) leg alive (prev _) ok.1.1
    exact ⟨⟨⟨ongoing, leg⟩, line⟩, ongoing.not_deadPosition, prev⟩

/-- The state after a line from the opening. -/
def endOf (ms : List Move) : GameState := ms.foldl stepState initialState

/-- Test a line, its clock, and a nonempty continuation to mate. -/
def lineOK (ms witness : List Move) (clock : Nat) : Bool :=
  prefixOK initialState ms && fewB (endOf ms) && decide ((endOf ms).halfMoveClock = clock) &&
    decide (clock < 150) && !witness.isEmpty && matePath (endOf ms).position witness

/-- An accepted row names a state that legal play reaches while the game
    is still going, with the recorded clock. Earlier repetitions below
    the automatic limit are allowed and stay in the history. -/
theorem lineOK_sound {ms witness : List Move} {clock : Nat} (ok : lineOK ms witness clock = true) :
    ReachableState (endOf ms) ∧ Ongoing (endOf ms) ∧ (endOf ms).halfMoveClock = clock := by
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨path, few⟩, at_clock⟩, small⟩, some⟩, mate⟩ := ok
  have few := fewB_sound few
  refine ⟨.replay .initial (back path few (live_of_path mate)).1, ?_, at_clock⟩
  cases witness with
  | nil => simp at some
  | cons m rest =>
    simp only [matePath, Bool.and_eq_true] at mate
    exact .of_legalMove (legal_iff.mp mate.1) (live_of_path mate.2) (few _) (at_clock ▸ small)

/-! ## Reflection

Exchange the colors and reverse the ranks. A pair in the opening book
reaches one position by each order of moves, up to this reflection. -/

def flip (s : Square) : Square := ⟨s.file, s.rank.rev⟩

def reflect (p : Position) : Position where
  board := ⟨fun s => (p.board (flip s)).map fun x => ⟨x.color.opponent, x.kind⟩⟩
  sideToMove := p.sideToMove.opponent
  castling := ⟨p.castling.blackKingSide, p.castling.blackQueenSide,
    p.castling.whiteKingSide, p.castling.whiteQueenSide⟩
  enPassant := p.enPassant.map flip

def reflectMove (m : Move) : Move := ⟨flip m.fromSq, flip m.toSq, m.promotion⟩

/-- Both histories of a pair, with one clock and one reflected key. The
    direct order reuses the witness after reflecting its moves. -/
def pairOK (split direct witness : List Move) (clock : Nat) : Bool :=
  lineOK split witness clock && lineOK direct (witness.map reflectMove) clock &&
    decide (code (reflect (endOf direct).position) = code (endOf split).position)

theorem pairOK_sound {split direct witness : List Move} {clock : Nat}
    (ok : pairOK split direct witness clock = true) :
    (ReachableState (endOf split) ∧ Ongoing (endOf split) ∧ (endOf split).halfMoveClock = clock) ∧
    (ReachableState (endOf direct) ∧ Ongoing (endOf direct) ∧
      (endOf direct).halfMoveClock = clock) ∧
    positionKey (reflect (endOf direct).position) = positionKey (endOf split).position := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨lineOK_sound ok.1.1, lineOK_sound ok.1.2, keyCode_inj ok.2⟩

/-! ## Reading moves -/

def square? (file rank : Char) : Option Square := do
  let f ← "abcdefgh".toList.idxOf? file
  let r ← "12345678".toList.idxOf? rank
  if hf : f < 8 then if hr : r < 8 then return ⟨⟨f, hf⟩, ⟨r, hr⟩⟩
  none

def move? (word : String) : Option Move :=
  match word.toList with
  | [a, b, c, d] => return ⟨← square? a b, ← square? c d, none⟩
  | [a, b, c, d, e] => do
    let promoted ← match e with
      | 'q' => some PromotionPiece.queen
      | 'r' => some .rook
      | 'b' => some .bishop
      | 'n' => some .knight
      | _ => none
    return ⟨← square? a b, ← square? c d, some promoted⟩
  | _ => none

def line? (text : String) : Option (List Move) :=
  ((text.splitOn " ").filter (· ≠ "")).mapM move?

/-- One number per move. The kernel cannot evaluate the text functions
    above, so generated proofs store these numbers. -/
def packMove (m : Move) : Nat :=
  m.fromSq.file.val + 8 * m.fromSq.rank.val + 64 * (m.toSq.file.val + 8 * m.toSq.rank.val) +
    4096 * match m.promotion with
      | none => 0
      | some .queen => 1
      | some .rook => 2
      | some .bishop => 3
      | some .knight => 4

def unpackMove (n : Nat) : Move :=
  ⟨⟨⟨n % 8, Nat.mod_lt _ (by decide)⟩, ⟨n / 8 % 8, Nat.mod_lt _ (by decide)⟩⟩,
   ⟨⟨n / 64 % 8, Nat.mod_lt _ (by decide)⟩, ⟨n / 512 % 8, Nat.mod_lt _ (by decide)⟩⟩,
   match n / 4096 with
     | 0 => none
     | 1 => some .queen
     | 2 => some .rook
     | 3 => some .bishop
     | _ => some .knight⟩

end SolveChess.Regions
