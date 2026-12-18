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

private theorem latest_le (b : Blocked) (c : Color) (p : Position) (n : Nat) :
    latest b c p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [latest]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le ih

/-- Codes 1 through 150 are wins for the player to move. Codes 151 through
    250 are wins for the opponent. Code 0 means draw and 251 means mate. -/
def encode (b : Blocked) (p : Position) : UInt8 :=
  if IsCheckmate p then 251
  else if wins b p.sideToMove p 0 then
    UInt8.ofNatLT (latest b p.sideToMove p 149 + 1) (by
      have := latest_le b p.sideToMove p 149
      change _ < 256
      omega)
  else if wins b p.sideToMove.opponent p 0 then
    UInt8.ofNatLT (latest b p.sideToMove.opponent p 99 + 151) (by
      have := latest_le b p.sideToMove.opponent p 99
      change _ < 256
      omega)
  else 0

def decode (byte : UInt8) (turn : Color) (clock reps : Nat) : Outcome :=
  let n := byte.toNat
  if n = 251 then winnerOf turn.opponent
  else if n ≤ 150 then
    if clock < n ∧ reps < 5 then winnerOf turn else .draw
  else if clock + 150 < n ∧ reps < 3 then winnerOf turn.opponent else .draw

theorem encode_congr {b : Blocked} {p q : Position} (eq : positionKey p = positionKey q) :
    encode b p = encode b q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have mate : IsCheckmate p ↔ IsCheckmate q := by
    simp only [IsCheckmate, HasLegalMove, board, side, isLegalMove_iff_of_positionKey_eq eq]
  simp only [encode, mate, side, wins_congr eq, latest_congr eq]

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
theorem decode_eq (s : GameState) :
    decode (encode (freeze s) s.position) s.position.sideToMove s.halfMoveClock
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
    rw [by_turn, if_neg lost, if_pos win, encode, if_pos mate]
    rfl
  rw [nonmate mate, encode, if_neg mate]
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
    simp only [decode, UInt8.toNat_ofNatLT]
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
    simp only [decode, UInt8.toNat_ofNatLT]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    apply propext
    omega
  rw [if_neg opp, if_neg (not_and_of_not_right (repetitionCount s < 3) (no_win opp s.halfMoveClock))]
  simp [decode]

theorem decode_correct (s : GameState) :
    HasValue s (decode (encode (freeze s) s.position) s.position.sideToMove
      s.halfMoveClock (repetitionCount s)) := by
  rw [decode_eq]
  exact correct s

/-- A proposed byte can be verified with at most two root searches.
    Each individual search can still be large. -/
def check (b : Blocked) (p : Position) (byte : UInt8) : Bool :=
  let n := byte.toNat
  if IsCheckmate p then n == 251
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
  rw [encode]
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
    HasValue s (decode byte s.position.sideToMove s.halfMoveClock (repetitionCount s)) := by
  rw [← check_sound ok, ← eq, ← encode_congr key]
  exact decode_correct s

/-- Every canonical byte passes the boundary test. -/
theorem check_encode (b : Blocked) (p : Position) : check b p (encode b p) = true := by
  rw [encode]
  by_cases mate : IsCheckmate p
  · simp [check, mate]
  have boundary_ok (c : Color) (n : Nat) (w : wins b c p 0 = true)
      (bound : ∀ k, wins b c p k = true → k ≤ n) :
      wins b c p (latest b c p n) = true ∧ wins b c p (latest b c p n + 1) = false := by
    refine ⟨(latest_spec w (Nat.zero_le n)).2, Bool.eq_false_iff.mpr ?_⟩
    intro next
    exact Nat.not_succ_le_self _ ((cutoff w bound _).mp next)
  simp only [if_neg mate, check]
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
      HasValue s (decode byte s.position.sideToMove s.halfMoveClock (repetitionCount s)) :=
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
  rw [← decode_eq, ← decode_eq t, set, encode_congr key, clock, side]
  simp only [decode, three, five]

/-- Try short wins for either side first. The code for mate is special.
    This order can avoid a search from clock zero in a short forced win. -/
def candidates : List UInt8 :=
  251 :: (List.range 150).reverse.flatMap fun k =>
    if k < 100 then [UInt8.ofNat (k+1), UInt8.ofNat (k+151)]
    else [UInt8.ofNat (k+1)]

private theorem mem_candidates {n : Nat} (pos : 0 < n) (hi : n ≤ 251) :
    UInt8.ofNat n ∈ candidates := by
  rw [candidates, List.mem_cons, List.mem_flatMap]
  by_cases mate : n = 251
  · left
    rw [mate]
    rfl
  right
  by_cases own : n ≤ 150
  · refine ⟨n-1, by rw [List.mem_reverse, List.mem_range]; omega, ?_⟩
    split <;> simp [Nat.sub_add_cancel pos]
  · refine ⟨n-151, by rw [List.mem_reverse, List.mem_range]; omega, ?_⟩
    rw [if_pos (by omega)]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by rw [Nat.sub_add_cancel (by omega)]))

/-- Returning draw on exhaustion is sound because every nonzero result
    has a passing candidate. There is no depth or time cutoff. -/
def probe (b : Blocked) (p : Position) : UInt8 :=
  (candidates.find? (check b p)).getD 0

theorem probe_eq (b : Blocked) (p : Position) : probe b p = encode b p := by
  unfold probe
  cases h : candidates.find? (check b p) with
  | some byte => exact (check_sound (List.find?_some h)).symm
  | none =>
    have hi : (encode b p).toNat ≤ 251 := by
      have own := latest_le b p.sideToMove p 149
      have opp := latest_le b p.sideToMove.opponent p 99
      unfold encode
      split
      · decide
      split
      · rw [UInt8.toNat_ofNatLT]; omega
      split
      · rw [UInt8.toNat_ofNatLT]; omega
      · decide
    by_cases positive : 0 < (encode b p).toNat
    · have mem := mem_candidates positive hi
      rw [UInt8.ofNat_toNat] at mem
      exact absurd (check_encode b p) (List.find?_eq_none.mp h _ mem)
    apply UInt8.toNat_inj.mp
    change 0 = _
    omega

end SolveChess.Frozen
