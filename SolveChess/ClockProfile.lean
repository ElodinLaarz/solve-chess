import SolveChess.FrozenPlay

/-! # A byte for every halfmove clock

Fix the set of keys seen at least twice before searching. A position can
have only one possible winner across all clocks. Record the last winning
clock, with separate codes for mate and for no win. Immediate repetition
claims and fivefold draws at the input are handled when reading the byte.
-/

namespace SolveChess.Frozen

/-- Less elapsed time and fewer blocked keys can only help an attacker. -/
theorem wins_mono {b d : Blocked} {c : Color} {p : Position} {i k : Nat}
    (win : wins b c p k = true) (le : i ≤ k)
    (sub : ∀ x, b x = false → d x = false) : wins d c p i = true := by
  rcases wins_spec.mp win with mate | ⟨lt, now, legal, pieces, branches⟩
  · exact mate_wins mate _ _
  have transfer (m : Move) (hm : IsLegalMove p m) (h : Good b c p k m) :
      Good d c p i m := by
    rw [good_iff] at h ⊢
    rcases h with mate | ⟨small, free, w⟩
    · exact .inl mate
    have step : tick p i m ≤ tick p k m := by
      unfold tick
      split
      · exact Nat.le_refl _
      · exact Nat.succ_le_succ le
    exact .inr ⟨Nat.lt_of_le_of_lt step small, sub _ free, wins_mono w step sub⟩
  refine wins_spec.mpr (.inr ⟨Nat.lt_of_le_of_lt le lt, now.imp_right (Nat.lt_of_le_of_lt le),
    legal, pieces, ?_⟩)
  split at branches <;> rename_i h
  · obtain ⟨m, hm, good⟩ := branches
    rw [if_pos h]
    exact ⟨m, hm, transfer m hm good⟩
  · rw [if_neg h]
    exact fun m hm => transfer m hm (branches m hm)
termination_by stateMeasure ⟨p, k, []⟩
decreasing_by exact stateMeasure_lt_of_legalMove (s := ⟨p, k, []⟩) lt hm

private theorem distinct (c : Color) : c ≠ c.opponent := by cases c <;> decide

/-- Even with an arbitrary fixed set, both sides cannot pass the same test. -/
private theorem exclusive {b : Blocked} {p : Position} {k : Nat}
    (own : wins b p.sideToMove p k = true)
    (opp : wins b p.sideToMove.opponent p k = true) : False := by
  rcases wins_spec.mp own with mate | ⟨lt, _, legal, _, one⟩
  · exact distinct _ mate.2.symm
  rcases wins_spec.mp opp with mate | ⟨_, _, _, _, all⟩
  · exact mate.1.2 legal
  rw [if_pos rfl] at one
  rw [if_neg (distinct _)] at all
  obtain ⟨m, hm, h⟩ := one
  have both := all m hm
  unfold Good at h both
  dsimp only at h both
  split at h <;> rename_i caseH
  · rw [if_pos caseH] at both
    apply exclusive (p := applyMove p m) (k := tick p k m) (b := b) both
    simpa only [applyMove, Color.opponent_opponent] using h
  · rw [if_neg caseH] at both
    exact distinct _ (h.2.symm.trans both.2)
termination_by stateMeasure ⟨p, k, []⟩
decreasing_by exact stateMeasure_lt_of_legalMove (s := ⟨p, k, []⟩) lt hm

/-- If either side wins at the sampled clock, compute its full cutoff.
    Zero only rules out a win at that clock. -/
private def sample (b : Blocked) (p : Position) (k : Nat) : UInt8 :=
  if IsCheckmate p then 251
  else if wins b p.sideToMove p k then
    UInt8.ofNatLT (latest b p.sideToMove p 149 + 1) (by
      have := latest_le b p.sideToMove p 149
      change _ < 256
      omega)
  else if wins b p.sideToMove.opponent p k then
    UInt8.ofNatLT (latest b p.sideToMove.opponent p 99 + 151) (by
      have := latest_le b p.sideToMove.opponent p 99
      change _ < 256
      omega)
  else 0

/-- Two failed searches at clock zero settle a draw for all clocks. -/
def encode (b : Blocked) (p : Position) : UInt8 := sample b p 0

/-- Codes 100-149 are impossible by wins_ge_99. Codes 252-255 are unused. -/
def validByte (byte : UInt8) : Bool :=
  decide (byte.toNat ≤ 99 ∨ 150 ≤ byte.toNat ∧ byte.toNat ≤ 251)

theorem encode_valid (b : Blocked) (p : Position) : validByte (encode b p) = true := by
  have own := latest_range b p
  have opp := latest_le b p.sideToMove.opponent p 99
  unfold encode sample
  split
  · decide
  split
  · simp only [validByte, UInt8.toNat_ofNatLT, decide_eq_true_eq]
    omega
  split
  · simp only [validByte, UInt8.toNat_ofNatLT, decide_eq_true_eq]
    omega
  · decide

private def readCode (byte : UInt8) (turn : Color) (clock reps : Nat) : Outcome :=
  let n := byte.toNat
  if n = 251 then winnerOf turn.opponent
  else if n ≤ 150 then
    if clock < n ∧ reps < 5 then winnerOf turn else .draw
  else if clock + 150 < n ∧ reps < 3 then winnerOf turn.opponent else .draw

/-- Reject unassigned codes. Use check to validate a code against a position. -/
def decode (byte : UInt8) (turn : Color) (clock reps : Nat) : Option Outcome :=
  if validByte byte then some (readCode byte turn clock reps) else none

@[simp] theorem decode_zero (turn : Color) (clock reps : Nat) :
    decode 0 turn clock reps = some .draw := by
  simp [decode, validByte, readCode]

/-- An invalid byte cannot witness the game value. -/
def DecodedValue (s : GameState) : Option Outcome → Prop
  | some o => HasValue s o
  | none => False

theorem encode_congr {b : Blocked} {p q : Position} (eq : positionKey p = positionKey q) :
    encode b p = encode b q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have mate : IsCheckmate p ↔ IsCheckmate q := by
    simp only [IsCheckmate, HasLegalMove, board, side, isLegalMove_iff_of_positionKey_eq eq]
  simp only [encode, sample, mate, side, wins_congr eq, latest_congr eq]

private theorem cutoff {b : Blocked} {p : Position} {c : Color} {n : Nat}
    (win : wins b c p 0 = true) (limit : ∀ k, wins b c p k = true → k ≤ n)
    (k : Nat) : wins b c p k = true ↔ k ≤ latest b c p n := by
  constructor
  · exact fun h => (latest_spec h (limit _ h)).1
  · exact fun h => wins_mono (latest_spec win (Nat.zero_le n)).2 h (fun _ h => h)

private theorem no_win {b : Blocked} {p : Position} {c : Color}
    (h : wins b c p 0 ≠ true) (k : Nat) : wins b c p k ≠ true :=
  fun w => h (wins_mono w (Nat.zero_le k) (fun _ h => h))

private theorem by_turn (s : GameState) :
    value s = if test s s.position.sideToMove then winnerOf s.position.sideToMove
      else if test s s.position.sideToMove.opponent then winnerOf s.position.sideToMove.opponent
      else .draw := by
  unfold value
  cases s.position.sideToMove with
  | white => rfl
  | black =>
    change _ = if test s .black then Outcome.blackWins
      else if test s .white then Outcome.whiteWins else Outcome.draw
    by_cases w : test s .white = true
    · have no : test s .black ≠ true := by
        intro b
        exact absurd (HasValue.unique (s := s) (o₁ := .whiteWins) (o₂ := .blackWins)
          (test_iff.mp w) (test_iff.mp b)) (by decide)
      rw [if_pos w, if_neg no, if_pos w]
    · simp only [if_neg w]

private theorem away (c : Color) : c.opponent ≠ c := Ne.symm (distinct c)

private theorem nonmate {s : GameState} (nm : ¬ IsCheckmate s.position) :
    value s =
      if repetitionCount s < 5 ∧ wins (freeze s) s.position.sideToMove s.position s.halfMoveClock = true
      then winnerOf s.position.sideToMove
      else if repetitionCount s < 3 ∧
          wins (freeze s) s.position.sideToMove.opponent s.position s.halfMoveClock = true
        then winnerOf s.position.sideToMove.opponent else .draw := by
  rw [by_turn]
  have eq (c : Color) : test s c = true ↔
      (repetitionCount s < 5 ∧ (s.position.sideToMove = c ∨ repetitionCount s < 3)) ∧
      wins (freeze s) c s.position s.halfMoveClock = true := by
    unfold test
    split <;> simp [*, Mate]
  have lim : repetitionCount s < 5 ∧ repetitionCount s < 3 ↔ repetitionCount s < 3 := by omega
  simp only [eq, distinct, true_or, false_or, and_true, lim]

/-- One byte suffices for all clock values, even at the claim and
    automatic-draw boundaries. The set used to build the byte is fixed. -/
private theorem readCode_eq (s : GameState) :
    readCode (encode (freeze s) s.position) s.position.sideToMove s.halfMoveClock
      (repetitionCount s) = value s := by
  by_cases mate : IsCheckmate s.position
  · have win : test s s.position.sideToMove.opponent = true := by
      unfold test
      split
      · exact mate_wins ⟨mate, rfl⟩ _ _
      · exact decide_eq_true ⟨mate, rfl⟩
    have lost : test s s.position.sideToMove ≠ true := by
      unfold test
      split
      · intro h
        rcases wins_spec.mp h with h | ⟨_, _, moves, _⟩
        · exact away _ h.2
        · exact mate.2 moves
      · simp [Mate]
    rw [by_turn, if_neg lost, if_pos win, encode, sample, if_pos mate]
    rfl
  rw [nonmate mate, encode, sample, if_neg mate]
  let b := freeze s
  let p := s.position
  let t := p.sideToMove
  by_cases own : wins b t p 0 = true
  · rw [if_pos own]
    have bound (k : Nat) (h : wins b t p k = true) : k ≤ 149 := by
      rcases wins_spec.mp h with h | ⟨lt, _⟩
      · exact (mate h.1).elim
      · omega
    have limit := latest_le b t p 149
    have no := no_win (exclusive own) s.halfMoveClock
    rw [if_neg (not_and_of_not_right (repetitionCount s < 3) no)]
    dsimp only [b, t, p] at *
    simp only [cutoff own bound s.halfMoveClock]
    simp only [readCode, UInt8.toNat_ofNatLT]
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [Nat.lt_succ_iff, and_comm]
  rw [if_neg own, if_neg (not_and_of_not_right (repetitionCount s < 5) (no_win own s.halfMoveClock))]
  by_cases opp : wins b t.opponent p 0 = true
  · rw [if_pos opp]
    have bound (k : Nat) (h : wins b t.opponent p k = true) : k ≤ 99 := by
      rcases wins_spec.mp h with h | ⟨_, side, _⟩
      · exact (mate h.1).elim
      · have lt := side.resolve_left (distinct _)
        omega
    have limit := latest_le b t.opponent p 99
    dsimp only [b, t, p] at *
    simp only [cutoff opp bound s.halfMoveClock]
    simp only [readCode, UInt8.toNat_ofNatLT]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    apply propext
    omega
  rw [if_neg opp, if_neg (not_and_of_not_right (repetitionCount s < 3) (no_win opp s.halfMoveClock))]
  simp [readCode]

theorem decode_eq (s : GameState) :
    decode (encode (freeze s) s.position) s.position.sideToMove s.halfMoveClock
      (repetitionCount s) = some (value s) := by
  rw [decode, if_pos (encode_valid _ _), readCode_eq]

theorem decode_correct (s : GameState) :
    DecodedValue s (decode (encode (freeze s) s.position) s.position.sideToMove
      s.halfMoveClock (repetitionCount s)) := by
  rw [decode_eq]
  exact correct s

/-- A proposed byte can be verified with at most two root searches.
    Each individual search can still be large. -/
def check (b : Blocked) (p : Position) (byte : UInt8) : Bool :=
  let n := byte.toNat
  if !validByte byte then false
  else if IsCheckmate p then n == 251
  else if n = 0 then !wins b p.sideToMove p 0 && !wins b p.sideToMove.opponent p 0
  else if n ≤ 150 then wins b p.sideToMove p (n-1) && !wins b p.sideToMove p n
  else if n ≤ 250 then
    wins b p.sideToMove.opponent p (n-151) && !wins b p.sideToMove.opponent p (n-150)
  else false

private theorem boundary {b : Blocked} {p : Position} {c : Color} {k j n : Nat}
    (h : wins b c p k = true) (fail : wins b c p j = false)
    (succ : k + 1 = j) (lt : k ≤ n) : latest b c p n = k := by
  obtain ⟨le, win⟩ := latest_spec h lt
  by_cases eq : latest b c p n = k
  · exact eq
  have low : j ≤ latest b c p n := by omega
  exact absurd (wins_mono win low (fun _ x => x)) (by simp [fail])

theorem check_sound {b : Blocked} {p : Position} {byte : UInt8}
    (ok : check b p byte = true) : encode b p = byte := by
  apply UInt8.toNat_inj.mp
  unfold check at ok
  dsimp only at ok
  split at ok
  · contradiction
  rw [encode, sample]
  split at ok <;> rename_i mate
  · rw [if_pos mate]
    exact (beq_iff_eq.mp ok).symm
  rw [if_neg mate]
  split at ok <;> rename_i zero
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp [ok.1, ok.2, zero]
  split at ok <;> rename_i side
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    have win := wins_mono ok.1 (Nat.zero_le _) (fun _ h => h)
    rw [if_pos win, UInt8.toNat_ofNatLT, boundary ok.1 ok.2 (by omega) (by omega)]
    omega
  split at ok <;> rename_i lim
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    have win := wins_mono ok.1 (Nat.zero_le _) (fun _ h => h)
    rw [if_neg (fun h => exclusive h win), if_pos win, UInt8.toNat_ofNatLT,
      boundary ok.1 ok.2 (by omega) (by omega)]
    omega
  contradiction

/-- A single accepted byte settles the outcome at every clock on this
    position, for any input with the same frozen keys. -/
theorem checked_value {b : Blocked} {p : Position} {byte : UInt8}
    (ok : check b p byte = true) (s : GameState)
    (key : positionKey s.position = positionKey p) (eq : freeze s = b) :
    DecodedValue s (decode byte s.position.sideToMove s.halfMoveClock (repetitionCount s)) := by
  rw [← check_sound ok, ← eq, ← encode_congr key]
  exact decode_correct s

/-- Every canonical byte passes the boundary test. -/
theorem check_encode (b : Blocked) (p : Position) : check b p (encode b p) = true := by
  simp only [check, encode_valid, Bool.not_true, Bool.false_eq_true, if_false]
  rw [encode, sample]
  by_cases mate : IsCheckmate p
  · simp [mate]
  have boundary_ok (c : Color) (n : Nat) (w : wins b c p 0 = true)
      (bound : ∀ k, wins b c p k = true → k ≤ n) :
      wins b c p (latest b c p n) = true ∧ wins b c p (latest b c p n + 1) = false := by
    refine ⟨(latest_spec w (Nat.zero_le n)).2, Bool.eq_false_iff.mpr ?_⟩
    intro next
    exact Nat.not_succ_le_self _ ((cutoff w bound _).mp next)
  simp only [if_neg mate]
  split
  · rename_i w
    have ok := boundary_ok p.sideToMove 149 w (by
      intro k h
      rcases wins_spec.mp h with m | ⟨lt, _⟩
      · exact (mate m.1).elim
      · omega)
    have lim := latest_le b p.sideToMove p 149
    simp only [UInt8.toNat_ofNatLT]
    rw [if_neg (by omega), if_pos (by omega)]
    simp [ok.1, ok.2]
  split
  · rename_i w
    have ok := boundary_ok p.sideToMove.opponent 99 w (by
      intro k h
      rcases wins_spec.mp h with m | ⟨_, side, _⟩
      · exact (mate m.1).elim
      · have := side.resolve_left (distinct _)
        omega)
    have lim := latest_le b p.sideToMove.opponent p 99
    simp only [UInt8.toNat_ofNatLT]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp [ok.1, ok.2]
  · simp_all

theorem check_iff {b : Blocked} {p : Position} {byte : UInt8} :
    check b p byte = true ↔ encode b p = byte :=
  ⟨check_sound, fun eq => eq ▸ check_encode b p⟩

/-- For a fixed set and position key, one byte works simultaneously
    for all histories inducing that set and for every halfmove clock. -/
theorem one_byte (b : Blocked) (p : Position) :
    ∃ byte : UInt8, ∀ s : GameState, positionKey s.position = positionKey p → freeze s = b →
      DecodedValue s (decode byte s.position.sideToMove s.halfMoveClock (repetitionCount s)) :=
  ⟨encode b p, checked_value (check_encode b p)⟩

/-- The order of the input history, all singleton keys and counts above
    two on other keys can be forgotten for perfect-play value. -/
theorem value_congr {s t : GameState}
    (key : positionKey s.position = positionKey t.position)
    (clock : s.halfMoveClock = t.halfMoveClock) (set : freeze s = freeze t)
    (three : repetitionCount s < 3 ↔ repetitionCount t < 3)
    (five : repetitionCount s < 5 ↔ repetitionCount t < 5) :
    value s = value t := by
  have side : s.position.sideToMove = t.position.sideToMove := congrArg PositionKey.sideToMove key
  rw [← readCode_eq, ← readCode_eq t, set, encode_congr key, clock, side]
  simp only [readCode, three, five]

/-- Start at a caller-supplied clock, for example 97 for a short win.
    If neither side wins there, fall back to clock zero. Use encode directly
    for an unknown position. No scan of candidate bytes is needed. -/
def probe (b : Blocked) (p : Position) (clock : Nat) : UInt8 :=
  if clock = 0 then encode b p
  else
    let byte := sample b p clock
    if byte = 0 then encode b p else byte

theorem probe_eq (b : Blocked) (p : Position) (clock : Nat) :
    probe b p clock = encode b p := by
  have agree : sample b p clock = 0 ∨ sample b p clock = encode b p := by
    unfold encode sample
    split
    · exact .inr rfl
    by_cases own : wins b p.sideToMove p clock = true
    · rw [if_pos own, if_pos (wins_mono own (Nat.zero_le _) (fun _ h => h))]
      exact .inr rfl
    rw [if_neg own]
    split
    · rename_i opp
      have win := wins_mono opp (Nat.zero_le _) (fun _ h => h)
      rw [if_neg (fun h => exclusive h win), if_pos win]
      exact .inr rfl
    · exact .inl rfl
  unfold probe
  split
  · rfl
  dsimp only
  split
  · rfl
  · exact agree.resolve_left ‹_›

end SolveChess.Frozen
