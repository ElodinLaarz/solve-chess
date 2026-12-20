import SolveChess.Reflect.ReachExit
import SolveChess.Reflect.Finish

/-! # Refute a forced mate made entirely of checks

At every attacking turn, exhibit a legal reply to each legal check.
The defender only needs to survive through the specified deadline.
-/

namespace SolveChess.Reflect.Split.Develop.Block

open Horizon OpeningCertificate Bounds

variable {n : Nat} {p q : Position} {s : GameState} {c : Color} {g : Strategy c}

def Checks (p : Position) (m : Move) : Prop :=
  let q := applyMove p m
  InCheck q.board q.sideToMove

def Survives : Nat → Position → Prop
  | 0, _ => True
  | n+1, p => ∀ m, IsLegalMove p m → Checks p m →
    ∃ d, IsLegalMove (applyMove p m) d ∧ Survives n (applyMove (applyMove p m) d)

inductive Tree where
  | fork (edges : List (Move × Move × Tree))

def test : Nat → Position → Tree → Bool
  | 0, _, _ => true
  | n+1, p, .fork es =>
    ((fastLegalMoves p).all fun a =>
      let q := applyMove p a
      !Fast.fastInCheck q.board q.sideToMove || es.any fun e => e.1 == a) &&
    es.all fun (a,d,t) => okMove (applyMove p a) d && test n (applyMove (applyMove p a) d) t

def branch (p : Position) (n : Nat) (e : Move × Move × Tree) :=
  let (a,d,t) := e
  okMove (applyMove p a) d && test n (applyMove (applyMove p a) d) t

theorem fork {es : List (Move × Move × Tree)}
    (seen : ((fastLegalMoves p).all fun a =>
      let q := applyMove p a
      !Fast.fastInCheck q.board q.sideToMove || es.any fun e => e.1 == a) = true)
    (arms : es.all (branch p n) = true) : test (n+1) p (.fork es) = true :=
  (Bool.and_eq_true _ _).mpr ⟨seen, arms⟩

theorem cons {es : List (Move × Move × Tree)} {a d : Move} {t : Tree}
    (leg : okMove (applyMove p a) d = true)
    (next : test n (applyMove (applyMove p a) d) t = true)
    (rest : es.all (branch p n) = true) :
    ((a,d,t) :: es).all (branch p n) = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨leg, next⟩, rest⟩

theorem sound {t : Tree} (ok : test n p t = true) : Survives n p := by
  induction n generalizing p t with
  | zero => trivial
  | succ n ih =>
    cases t with
    | fork es =>
      simp only [test, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, beq_iff_eq] at ok
      intro a leg check
      have seen := ok.1 a ((mem_fastLegalMoves_iff _ _).mpr leg)
      have yes := Fast.fastInCheck_iff.mpr (show InCheck (applyMove p a).board
        (applyMove p a).sideToMove from check)
      obtain ⟨⟨m,d,sub⟩, mem, eq⟩ := seen.resolve_left (by simp [yes])
      change m = a at eq
      subst m
      obtain ⟨legal, tail⟩ := ok.2 _ mem
      exact ⟨d, Contact.legal_ok legal, ih tail⟩

theorem mirror (blocked : Survives n p) : Survives n (pos p) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    intro a leg check
    have old : Checks p (move a) := by
      unfold Checks at check ⊢
      rw [← move_move a, apply_move] at check
      exact Reflect.check.mp check
    obtain ⟨d, can, later⟩ := blocked (move a) (legal.mp (by simpa)) old
    rw [← move_move a, apply_move]
    refine ⟨move d, legal.mpr can, ?_⟩
    rw [apply_move]
    exact ih later

/-- Some legal line following this strategy includes a non-check
    by the winning player, including the move itself in the line. -/
def Breaks (c : Color) (g : Strategy c) (s : GameState) : Prop :=
  ∃ ms m, LegalLine s (ms ++ [m]) ∧ Permits c g s (ms ++ [m]) ∧
    let p := (ms.foldl stepState s).position
    p.sideToMove = c ∧ ¬ Checks p m

private theorem prepend {m : Move} (step : LegalLine s [m]) (kept : Permits c g s [m])
    (later : Breaks c g (stepState s m)) : Breaks c g s := by
  obtain ⟨ms, d, line, plays, rest⟩ := later
  exact ⟨m :: ms, d, ⟨step.1, line⟩, ⟨kept.1, plays⟩, rest⟩

theorem required {k : Nat} (win : ForcesBy c g s k) (limit : k ≤ 2*n)
    (turn : s.position.sideToMove = c) (blocked : Survives n s.position) : Breaks c g s := by
  induction n generalizing s k with
  | zero =>
    have := win.2 [] trivial trivial (Shelter.winningMove win.1 turn).1
    omega
  | succ n ih =>
    obtain ⟨live, m, pick, leg⟩ := Shelter.winningMove win.1 turn
    by_cases check : Checks s.position m
    · obtain ⟨d, can, later⟩ := blocked m leg check
      obtain ⟨line, plays, _⟩ := playPair win.1 turn pick leg can
      have tail := ih (win.restrictTo line plays) (by simp; omega)
        (by simp [stepState, applyMove, turn]) later
      exact prepend ⟨line.1, trivial⟩ ⟨plays.1, trivial⟩ (prepend line.2 plays.2 tail)
    exact ⟨[], m, ⟨⟨live, leg⟩, trivial⟩, ⟨fun _ => pick, trivial⟩, turn, check⟩

theorem escape {a : Move} (win : ForcesBy c g s (2*n)) (side : s.position.sideToMove ≠ c)
    (leg : IsLegalMove s.position a) (blocked : Survives n (applyMove s.position a)) :
    Breaks c g s := by
  have live := liveWin win.1 (fun mat => mat.1.2 ⟨a,leg⟩)
  have path : LegalLine s [a] := ⟨⟨live,leg⟩,trivial⟩
  have plays : Permits c g s [a] := ⟨fun h => (side h).elim, trivial⟩
  apply prepend path plays
  exact required (win.restrictTo path plays) (Nat.sub_le _ _)
    (by simp [stepState, applyMove, Horizon.opponent side]) blocked

def Needed (x : Finish.Case) : Prop :=
  (∀ g, ForcesBy .black g (endOf x.direct) (2*x.depth) → Breaks .black g (endOf x.direct)) ∧
  (∀ g, ForcesBy .white g (endOf x.split) (2*x.depth) → Breaks .white g (endOf x.split))

theorem both {x : Finish.Case} {t : Tree} {a : Move}
    (paths : x.paths = true) (leg : okMove x.position a = true)
    (cert : test x.depth (applyMove x.position a) t = true) : Needed x := by
  simp only [Finish.Case.paths, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at paths
  obtain ⟨⟨_, eq⟩, turn⟩ := paths
  have direct : x.position.sideToMove = .white := turn
  have other : (pos (endOf x.split).position).sideToMove = .white :=
    (congrArg PositionKey.sideToMove eq).trans direct
  have ok := Contact.legal_ok leg
  constructor
  · intro g win
    exact escape win (by simp [turn]) ok (sound cert)
  intro g win
  have old := (isLegalMove_iff_of_positionKey_eq eq a).mpr ok
  have newer := legal.mpr old
  rw [pos_pos] at newer
  have block := sound cert
  change Survives x.depth (applyMove (endOf x.direct).position a) at block
  rw [← applyMove_eq_of_positionKey_eq eq] at block
  have mirrored := mirror block
  rw [← apply_move, pos_pos] at mirrored
  apply escape win _ newer mirrored
  change (endOf x.split).position.sideToMove.opponent = .white at other
  intro bad
  simp [bad] at other

end SolveChess.Reflect.Split.Develop.Block
