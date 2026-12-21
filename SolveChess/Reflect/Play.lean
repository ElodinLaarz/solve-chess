import SolveChess.Reflect.Deadline
import SolveChess.Horizon.Guard

/-! # Playing the finite defense

Before the cut, choose a legal reply by looking up the destination
or ending the game. At the cut, use the independently stated bound
on all exits. A later turn needs a shorter search. The same rule
plays for both sides by treating the attacking pieces as White.
-/

namespace SolveChess.Reflect.Split.Develop

open Bounds Horizon Frozen OpeningCertificate

variable {b : Book} {n r : Nat} {p q : Position} {a : Move} {c : Color}

/-- From every exit, the attack fails for the next r turns. -/
def HoldsExits (b : Book) (r : Nat) : Prop :=
  ∀ e ∈ b.exits.entries, rush .white r e.position = false

/-- The bounded defense ignores clocks and earlier repetitions.
    It can accept a larger set of replies than the full-game player. -/
def accept (b : Book) (r n : Nat) (p : Position) : Bool :=
  if n < r then !rush .white n p
  else
    ((b.home.find? p).isSome && decide (n + b.turn.lower p ≤ b.rounds + r)) ||
    ((b.exits.find? p).isSome && decide (n ≤ r)) || (fastLegalMoves p).isEmpty

private theorem inside_ok (found : (b.home.find? p).isSome = true)
    (time : n + b.turn.lower p ≤ b.rounds + r) (early : r ≤ n) :
    accept b r n p = true := by
  simp [accept, Nat.not_lt.mpr early, found, time]

private theorem safe (ok : check b = true) (extra : HoldsExits b r)
    (h : accept b r n p = true) (late : n ≤ r) : rush .white n p ≠ true := by
  intro yes
  unfold accept at h
  split at h
  · simp [yes] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists,
    decide_eq_true_eq, List.isEmpty_iff] at h
  rcases h with (⟨⟨k, found⟩, time⟩ | ⟨⟨k, found⟩, _⟩) | over
  · obtain ⟨e, mem, win⟩ := exit ok (Replies.listed_iff.mpr ⟨_, found, Nat.le_refl k⟩) time yes
    exact Bool.false_ne_true ((extra e mem).symm.trans win)
  · obtain ⟨e, mem, eq, _⟩ := Table.find?_mem found
    have win := longer yes late
    rw [← key eq, extra e mem] at win
    contradiction
  cases n with
  | zero => contradiction
  | succ n => simp [rush, over] at yes

/-- Before the cut use the book. At and after the cut, the failure
    of the attack supplies an escape for every move. -/
theorem respond (ok : check b = true) (extra : HoldsExits b r)
    (side : p.sideToMove = .white) (h : accept b r (n+1) p = true)
    (leg : IsLegalMove p a) :
    let q := applyMove p a
    ¬ IsCheckmate q ∧ (HasLegalMove q →
      ∃ d, IsLegalMove q d ∧ accept b r n (applyMove q d) = true) := by
  by_cases late : n + 1 ≤ r
  · have no := safe ok extra h late
    constructor
    · exact fun mate => no (next.mpr ⟨a, leg, .inl ⟨mate, by simp [applyMove, side]⟩⟩)
    intro has
    apply Classical.byContradiction
    intro none
    apply no
    refine next.mpr ⟨a, leg, .inr ⟨has, fun d legal => ?_⟩⟩
    apply Bool.of_not_eq_false
    exact fun bad => none ⟨d, legal, by simp [accept, show n < r by omega, bad]⟩
  simp only [accept, if_neg (by omega : ¬ n+1 < r), Bool.or_eq_true, Bool.and_eq_true,
    Option.isSome_iff_exists, decide_eq_true_eq, List.isEmpty_iff] at h
  rcases h with (⟨⟨_, found⟩, time⟩ | ⟨_, late'⟩) | over
  · obtain ⟨e, mem, eq, _⟩ := Table.find?_mem found
    rw [← b.turn.lower_respects _ _ eq] at time
    rw [← applyMove_eq_of_positionKey_eq eq]
    obtain ⟨d, legal, target⟩ := reply ((rows ok mem).2 a
      ((isLegalMove_iff_of_positionKey_eq eq _).mpr leg))
    refine ⟨fun mate => mate.2 ⟨d, legal⟩, fun _ => ⟨d, legal, ?_⟩⟩
    rcases target with mate | ⟨back, bound⟩ | ⟨last, leave⟩
    · have empty : fastLegalMoves (applyMove (applyMove e.position a) d) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun m hm => mate.2 ⟨m, (mem_fastLegalMoves_iff _ _).mp hm⟩
      simp [accept, show ¬ n < r by omega, empty]
    · obtain ⟨_, inside, _⟩ := Replies.listed_iff.mp back
      exact inside_ok (by rw [inside]; rfl) (by omega) (by omega)
    obtain ⟨_, outside, _⟩ := Replies.listed_iff.mp leave
    simp [accept, show n = r by omega, outside]
  · contradiction
  have := (mem_fastLegalMoves_iff _ _).mpr leg
  simp [over] at this

/-- Normalize only for lookup. Move generation uses the real board. -/
def view (c : Color) (p : Position) := if c = .white then p else pos p

theorem eitherSide (ok : check b = true) (extra : HoldsExits b r)
    (side : p.sideToMove = c) (h : accept b r (n+1) (view c p) = true)
    (leg : IsLegalMove p a) :
    let q := applyMove p a
    ¬ IsCheckmate q ∧ (HasLegalMove q →
      ∃ d, IsLegalMove q d ∧ accept b r n (view c (applyMove q d)) = true) := by
  cases c with
  | white => exact respond ok extra side h leg
  | black =>
    have white : (pos p).sideToMove = .white := by simp [pos, side, Color.opponent]
    have good := respond ok extra white h (legal.mpr leg)
    simp only [apply_move, mate, movable] at good
    refine ⟨good.1, fun has => ?_⟩
    obtain ⟨d, can, fits⟩ := good.2 has
    refine ⟨move d, legal.mp (by simpa), ?_⟩
    change accept b r n (pos (applyMove _ _)) = true
    rwa [← apply_move, move_move]

def select? (b : Book) (r n : Nat) (c : Color) (p : Position) : Option Move :=
  (fastLegalMoves p).find? fun d => accept b r n (view c (applyMove p d))

def openingPlies (c : Color) : Nat := if c = .white then 2 else 3

def endLength (b : Book) (r : Nat) (c : Color) : Nat :=
  initialState.history.length + openingPlies c + 2 * (b.rounds + r)

/-- The fallback claim is unreachable on a live, covered turn. -/
def play (b : Book) (r : Nat) (c : Color) : Strategy c.opponent := fun s =>
  if s.history.length < initialState.history.length + openingPlies c then
    policy c (if c = .white then black b.file else white b.file) s
  else
    let left := (endLength b r c - (s.history.length + 1)) / 2
    match select? b r left c s.position with
    | some d => .move d
    | none => .claimDrawNow

private theorem guardFrom {s : GameState} (ok : check b = true) (extra : HoldsExits b r)
    (side : s.position.sideToMove = c) (h : accept b r n (view c s.position) = true)
    (start : initialState.history.length + openingPlies c ≤ s.history.length)
    (time : s.history.length + 2*n = endLength b r c) :
    Guards c (play b r c) (2*n) s := by
  induction n generalizing s with
  | zero =>
    rw [Nat.mul_zero]
    exact fun mat => by have := mat.2; simp [side] at this
  | succ n ih =>
    rw [Nat.mul_succ]
    refine ⟨fun mat => by have := mat.2; simp [side] at this, fun _ => ?_⟩
    rw [if_pos side]
    intro a leg
    let t := stepState s a
    have no : t.position.sideToMove ≠ c := by simp [t, stepState, applyMove, side]
    obtain ⟨safe, can⟩ := eitherSide ok extra side h leg
    refine ⟨fun mat => safe mat.1, fun live => ?_⟩
    rw [if_neg no]
    have pick : ∃ d, select? b r n c t.position = some d := by
      obtain ⟨d, legal, good⟩ := can live.hasLegalMove
      cases eq : select? b r n c t.position with
      | some m => exact ⟨m, rfl⟩
      | none =>
        unfold select? at eq
        have bad := List.find?_eq_none.mp eq d ((mem_fastLegalMoves_iff _ _).mpr legal)
        exact (bad good).elim
    obtain ⟨d, picked⟩ := pick
    have valid : IsLegalMove t.position d :=
      (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some picked)
    have good := List.find?_some (show (fastLegalMoves t.position).find?
      (fun m => accept b r n (view c (applyMove t.position m))) = some d from picked)
    have len : t.history.length = s.history.length + 1 := rfl
    refine ⟨d, ?_, valid, ih (s := stepState t d) ?_ good ?_ ?_⟩
    · have past : ¬ t.history.length < initialState.history.length + openingPlies c := by omega
      have left : (endLength b r c - (t.history.length + 1)) / 2 = n := by omega
      change play b r c t = _
      simp [play, past, left, picked]
    · simp [t, stepState, applyMove, side]
    · simp only [stepState, List.length_cons]; omega
    · simp only [stepState, List.length_cons]; omega

private theorem readyRoot (ok : check b = true) (r : Nat) (leg : IsLegalMove initialPosition a)
    (eq : positionKey p = positionKey (direct b.file a)) :
    accept b r (b.rounds + r) p = true := by
  obtain ⟨h, t⟩ := starts ok leg
  obtain ⟨_, found, _⟩ := Replies.listed_iff.mp h
  apply inside_ok _ _ (by omega)
  · rw [b.home.find?_congr eq, found]; rfl
  · rw [b.turn.lower_respects _ _ eq]
    omega

/-- The very same exit test supplies playable guards from the opening
    for both colors. The split game uses one extra initial ply. -/
theorem guards (ok : check b = true) (extra : HoldsExits b r) (c : Color) :
    Guards c (play b r c) (openingPlies c + 2 * (b.rounds + r)) initialState := by
  cases c with
  | white =>
    apply (black_holds b.file).guard
    · intro t _ before
      rw [play, if_pos before]
      rfl
    rintro (_ | ⟨m, _ | ⟨d, _ | rest⟩⟩) len path kept _ <;> try simp [openingPlies] at len
    have eq : jump b.file = d := Action.move.inj (kept.2.1 rfl)
    subst d
    refine guardFrom ok extra rfl ?_ (Nat.le_refl _) ?_
    · exact readyRoot ok r path.1.2 rfl
    · rfl
  | black =>
    apply (white_holds b.file).guard
    · intro t _ before
      rw [play, if_pos before]
      rfl
    rintro (_ | ⟨u, _ | ⟨a, _ | ⟨v, _ | rest⟩⟩⟩) len path kept _ <;> try simp [openingPlies] at len
    have eq : white b.file initialPosition = u := Action.move.inj (kept.1 rfl)
    rw [(first b.file).2] at eq
    subst u
    have choice := after_single (f := b.file) (a := a) path.2.1.2
    have last : white b.file (applyMove (single b.file) a) = v := Action.move.inj (kept.2.2.1 rfl)
    rw [choice.2.1] at last
    subst v
    refine guardFrom ok extra rfl ?_ (Nat.le_refl _) ?_
    · exact readyRoot ok r choice.1 choice.2.2.2
    · rfl

/-- Both ninth-turn conclusions use the same timed table and exit test.
    A full-game sharing plan need not preserve these turn numbers. -/
theorem ninth (ok : check b = true) (size : b.rounds = 3) (extra : HoldsExits b 5)
    (c : Color) :
    Guards c (play b 5 c) (if c = .white then 18 else 19) initialState ∧
    ∀ g : Strategy c, ¬ ForcesBy c g initialState (if c = .white then 18 else 19) := by
  constructor
  · have h := guards ok extra c
    rw [size] at h
    cases c <;> exact h
  intro g win
  obtain ⟨e, mem, yes⟩ := opening (r := 5) ok win (by rw [size]; split <;> decide)
  exact Bool.false_ne_true ((extra e mem).symm.trans yes)

end SolveChess.Reflect.Split.Develop
