import SolveChess.Shelter.Play

/-! # All sixteen entries through the two ranks in front of the home rank

Keep the pawns at home. The king's knight covers its bishop's
pawn from the edge. The other knight blocks a diagonal and guards the rook pawn.
The queen's rook can move out and back.
The remaining five ranks are free in both patterns.
-/

namespace SolveChess.Entry

open Shelter Square Horizon

def layout (c : Color) (out : Bool) : Board := ⟨fun s =>
  let man (k : PieceKind) := some (⟨c.opponent, k⟩ : Piece)
  match depth c s with
  | 0 => match s.file.val with
    | 0 => if out then none else man .rook
    | 1 => if out then man .rook else none
    | 6 => none
    | _ => man (Board.backRankKind s.file)
  | 1 => man .pawn
  | 2 => if s.file.val = 7 ∨ s.file.val = 2 then man .knight else none
  | _ => none⟩

def ranks (c : Color) (out : Bool) : Mask := fun s =>
  if depth c s ≤ 2 then .fixed (layout c out s) else .free

def cover (c : Color) (t : Square) : Square × PieceKind :=
  let back := if c = .white then (7 : Fin 8) else 0
  let pawn := if c = .white then (6 : Fin 8) else 1
  if depth c t = 2 then
    (⟨if t.file.val = 0 then 1 else if t.file.val = 5 then 6 else
      ⟨t.file.val - 1, by omega⟩, pawn⟩, .pawn)
  else match t.file.val with
  | 0 => (if c = .white then c6 else c3, .knight)
  | 1 | 3 => (⟨2, back⟩, .bishop)
  | 2 | 4 => (⟨3, back⟩, .queen)
  | 5 => ((flank c).toSq, .knight)
  | 6 => (⟨5, back⟩, .bishop)
  | _ => (⟨7, back⟩, .rook)

def response (c : Color) (t : Square) : Move := ⟨(cover c t).1, t, none⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem covered (c : Color) (out : Bool) (t : Square) (lo : 0 < depth c t)
    (hi : depth c t ≤ 2) :
    canTake c (ranks c out) (cover c t).1 t (cover c t).2 := by
  have all : ∀ s ∈ Square.all, 0 < depth c s → depth c s ≤ 2 →
      canTake c (ranks c out) (cover c s).1 s (cover c s).2 := by
    cases c <;> cases out <;> decide +kernel
  exact all _ (Square.mem_all _) lo hi

theorem screened_home (c : Color) (out : Bool) (t : Square) (back : depth c t = 0) :
    screened c (ranks c out) t = true := by
  have all : ∀ s ∈ Square.all, depth c s = 0 → screened c (ranks c out) s = true := by
    cases c <;> cases out <;> decide +kernel
  exact all _ (Square.mem_all _) back

theorem rank_fit {b : Board} {c : Color} {out : Bool} :
    Fits c b (ranks c out) ↔ ∀ s, depth c s ≤ 2 → b s = layout c out s := by
  constructor
  · exact fun h s close => h.fixed (by simp [ranks, close])
  · intro agree s
    unfold ranks
    split
    · rename_i close
      simp [Cell.accepts, agree s close]
    · rfl

theorem safe (c : Color) (out : Bool) : secure c (ranks c out) = true := by
  cases c <;> cases out <;> decide +kernel

theorem no_attacker (c : Color) (out : Bool) (s : Square) :
    (layout c out s).all (fun x => x.color != c) = true := by
  have all : ∀ u ∈ Square.all, (layout c out u).all (fun x => x.color != c) = true := by
    cases c <;> cases out <;> decide +kernel
  exact all _ (Square.mem_all _)

end SolveChess.Entry
