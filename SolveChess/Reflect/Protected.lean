import SolveChess.Reflect.Play

/-! # Continue from a checked table with no unresolved exits

Rows are White turns after a defensive reply. For a reflected
game the same table protects White against Black. A clock of zero
at entry makes the defense available at every clock and history.
-/

namespace SolveChess.Reflect.Split.Develop.Protected

open Horizon Bounds Frozen

variable {g : Table} {c : Color} {s : GameState}

def check (g : Table) := Replies.check .white g (.ofList [])

def limit (g : Table) : Upper := Replies.extend .white g (fun _ => 150)

theorem valid (checked : check g = true) (p : Position) :
    UpperOK noKeys .white (limit g) p :=
  Replies.valid (hi := fun _ => 150) (fun _ _ _ => rfl) (fun _ => .inl (Nat.le_refl _))
    checked rfl p

def accepts (g : Table) (c : Color) (p : Position) :=
  p.sideToMove == c && Replies.listed g (view c p) 0

def play (g : Table) (c : Color) : Strategy c.opponent :=
  resume c (limit g ∘ view c)

theorem holds (checked : check g = true) (hit : accepts g c s.position = true) :
    ForcesAtLeastDraw c.opponent (play g c) s := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨side, known⟩ := hit
  have ok : ∀ p, UpperOK noKeys c (limit g ∘ view c) p := by
    cases c with
    | white => exact valid checked
    | black => exact Reflect.upper (valid checked)
  obtain ⟨k, found, le⟩ := Replies.listed_iff.mp known
  have turn : (view c s.position).sideToMove = .white := by
    cases c <;> simp [view, pos, side, Color.opponent]
  have enough : (limit g ∘ view c) s.position ≤ s.halfMoveClock := by
    simp [limit, Replies.extend, turn, Table.upperWith, Table.upper, found, Nat.eq_zero_of_le_zero le]
  have nm : ¬ Mate c s.position := by
    intro mate
    exact Color.opponent_ne_self _ (side ▸ mate.2)
  have eq : play g c = Bounds.defend noKeys c (limit g ∘ view c) (claimLimit s) := by
    funext t
    simp [play, resume, Bounds.defend, Request, noKeys]
  rw [eq]
  exact Bounds.defend_safe ok (fun _ h => by contradiction) enough nm

end SolveChess.Reflect.Split.Develop.Protected
