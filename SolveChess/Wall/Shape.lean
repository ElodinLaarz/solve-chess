import SolveChess.Shelter.Motion

/-! # A double row of interlocked pawns

The rank in the middle is full, with the colors alternating. Each
pawn has an enemy pawn immediately in front of it. The kings stay
behind the two rows of their own army. Each bishop travels on the
same square color as its own pawns.
-/

namespace SolveChess

structure Wall where
  middle : Fin 8
  shade : Fin 2
  deriving Repr, DecidableEq

namespace Wall

def tint (g : Wall) (c : Color) (s : Square) : Prop :=
  (s.file.val + s.rank.val) % 2 = if c = .white then g.shade.val else 1 - g.shade.val

def rear (g : Wall) (c : Color) (s : Square) : Prop :=
  if c = .white then s.rank.val + 1 < g.middle.val else g.middle.val + 1 < s.rank.val

def pawn (g : Wall) (c : Color) (s : Square) : Prop :=
  g.tint c s ∧ (s.rank = g.middle ∨
    if c = .white then s.rank.val + 1 = g.middle.val else g.middle.val + 1 = s.rank.val)

def allowed (g : Wall) (c : Color) (s : Square) (k : PieceKind) : Prop :=
  match k with
  | .pawn => g.pawn c s
  | .king => g.rear c s
  | .bishop => g.rear c s ∧ g.tint c s
  | _ => False

instance (g : Wall) (c : Color) (s : Square) : Decidable (g.pawn c s) := by
  unfold pawn tint
  split <;> infer_instance

instance (g : Wall) (c : Color) (s : Square) (k : PieceKind) :
    Decidable (g.allowed c s k) := by
  cases c <;> cases k <;> simp [allowed, rear, tint] <;> infer_instance

def Fits (g : Wall) (b : Board) : Prop :=
  (∀ s c, g.pawn c s → b s = some ⟨c, .pawn⟩) ∧
  ∀ s, (b s).all (fun x => decide (g.allowed x.color s x.kind)) = true

instance (g : Wall) (b : Board) : Decidable (g.Fits b) := by
  unfold Fits
  haveI (s : Square) : Decidable (∀ c, g.pawn c s → b s = some ⟨c, .pawn⟩) :=
    decidable_of_iff ((g.pawn .white s → b s = some ⟨.white, .pawn⟩) ∧
      (g.pawn .black s → b s = some ⟨.black, .pawn⟩))
      ⟨by rintro ⟨w, b⟩ c; cases c <;> assumption, fun h => ⟨h _, h _⟩⟩
  infer_instance

variable {g : Wall} {b : Board} {c : Color} {s t : Square} {k : PieceKind}

theorem Fits.kind (h : g.Fits b) (src : b s = some ⟨c, k⟩) : g.allowed c s k := by
  have ok := h.2 s
  simpa [src] using ok

theorem forward (h : g.pawn c s) (df : s.fileDiff t = 0)
    (dr : s.rankDiff t = pawnDir c) : g.pawn c.opponent t := by
  cases c <;> simp only [pawn, tint, Color.opponent, Square.fileDiff, Square.rankDiff,
    pawnDir, ↓reduceIte, reduceCtorEq] at * <;> omega

theorem misses (h : g.pawn c s) (df : (s.fileDiff t).natAbs = 1)
    (dr : s.rankDiff t = pawnDir c) (dst : g.allowed c.opponent t k) : False := by
  cases c <;> cases k <;> simp [allowed, pawn, tint, rear, Color.opponent, Square.fileDiff,
    Square.rankDiff, pawnDir] at * <;> omega

theorem apart (a : g.rear c s) (d : g.rear c.opponent t) : 1 < (s.rankDiff t).natAbs := by
  cases c <;> simp [rear, Color.opponent, Square.rankDiff] at * <;> omega

theorem noPawn (a : g.rear c s) (d : g.pawn c.opponent s) : False := by
  cases c <;> simp [rear, pawn, Color.opponent] at * <;> omega

theorem outside (a : g.rear c s) (d : g.pawn c s) : False := by
  cases c <;> simp [rear, pawn] at * <;> omega

private theorem neighbor (f : Fin 8) : ∃ j : Fin 8, ((f.val : Int) - j.val).natAbs = 1 := by
  revert f
  decide +kernel

/-- A king stepping up to its own pawn row either meets its own
    pawn or enters the attack of a pawn in the middle rank. -/
theorem guarded (a : g.rear c s) (near : (s.rankDiff t).natAbs ≤ 1)
    (out : ¬ g.rear c t) (free : ¬ g.pawn c t) :
    ∃ u, g.pawn c.opponent u ∧ u ≠ t ∧ (u.fileDiff t).natAbs = 1 ∧
      u.rankDiff t = pawnDir c.opponent := by
  obtain ⟨f, dist⟩ := neighbor t.file
  refine ⟨⟨f, g.middle⟩, ?_, ?_, dist, ?_⟩
  · cases c <;> simp [rear, pawn, tint, Color.opponent, Square.rankDiff] at * <;> omega
  · intro eq
    have e : f.val = t.file.val := congrArg (fun s : Square => s.file.val) eq
    omega
  · cases c <;> simp [rear, pawnDir, Color.opponent, Square.rankDiff] at * <;> omega

end Wall
end SolveChess
