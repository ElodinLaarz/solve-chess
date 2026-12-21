import SolveChess.Fifth.Split

/-! # A forced decision one turn beyond the opening bound -/

namespace SolveChess.Fifth.Diagonal

open Square Horizon OpeningCertificate

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def line : Color → List Move
  | .white => [⟨e2, e4, none⟩, ⟨g8, f6, none⟩, ⟨f1, c4, none⟩, ⟨f6, g8, none⟩,
   ⟨c4, f7, none⟩, ⟨e8, f7, none⟩, ⟨d1, h5, none⟩]
  | .black => [⟨a2, a3, none⟩, ⟨e7, e5, none⟩, ⟨g1, f3, none⟩, ⟨f8, c5, none⟩,
   ⟨f3, g1, none⟩, ⟨c5, f2, none⟩, ⟨e1, f2, none⟩, ⟨d8, h4, none⟩]

def decision (c : Color) := (line c).foldl stepState initialState
def walk (c : Color) : Move := if c = .white then ⟨f7, e6, none⟩ else ⟨f2, e3, none⟩
def step (c : Color) : Move := if c = .white then ⟨f7, f6, none⟩ else ⟨f2, f3, none⟩
def block (c : Color) : Move := if c = .white then ⟨g7, g6, none⟩ else ⟨g2, g3, none⟩
def after (c : Color) (d : Move) := stepState (decision c) d

/-- After interposing, go home unless the queen can be taken on
    the h-file or on the square where the pawn just blocked. -/
def fifth (c : Color) (p : Position) : Move :=
  let (h, r, g, k) := if c = .white then (h7, h8, g6, f7) else (h2, h1, g3, f2)
  if p.board h == some ⟨c, .queen⟩ then ⟨r, h, none⟩
  else if p.board g == some ⟨c, .queen⟩ then ⟨h, g, none⟩
  else ⟨k, home c, none⟩

theorem safe (c : Color) : Holds c (fifth c) 3 (after c (block c)).position := by
  apply Horizon.sound
  rw [Horizon.test, if_pos (by cases c <;> rfl), if_neg (by decide)]
  cases c
  all_goals
    iterate 12
      apply Fifth.next 3
      · as_aux_lemma => decide +kernel
    decide +kernel

theorem delay (c : Color) {f : Strategy c} {n : Nat} (short : n ≤ 4) :
    ¬ ForcesBy c f (after c (block c)) n :=
  (safe c).excludes_next (by cases c <;> rfl) short

end SolveChess.Fifth.Diagonal
