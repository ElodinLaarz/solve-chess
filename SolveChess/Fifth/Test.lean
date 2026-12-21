import SolveChess.Shelter.Filter
import SolveChess.Contact.Policy

/-! # A defense through the fifth attacking turn

Begin with the first two replies from the fourth-turn proof.
Then try to keep the king's knight in reserve for one more move.
When that fails, handle the remaining attacks directly.
-/

namespace SolveChess.Fifth

open Horizon Shelter Square

def fork (c : Color) (b : Board) : Bool :=
  let (u, v, w) := if c = .white then (c4, f3, h5) else (c5, f6, h4)
  b u == some ⟨c, .bishop⟩ &&
    (b v == some ⟨c, .queen⟩ || b w == some ⟨c, .queen⟩)

def middle (c : Color) : Move :=
  if c = .white then ⟨b8, c6, none⟩ else ⟨b1, c3, none⟩

def typical (c : Color) (t : Square) : Move :=
  let back := if c = .white then (7 : Fin 8) else 0
  let src : Square :=
    if depth c t = 0 then
      match t.file.val with
      | 2 => ⟨0, back⟩
      | 6 => ⟨7, back⟩
      | _ => ⟨4, back⟩
    else
      match Shelter.answer c t with
      | .take s _ => if s = (flank c).toSq then home c else s
      | _ => home c
  if depth c t = 0 && t.file.val == 7 then flank c else ⟨src, t, none⟩

def options (c : Color) : List Move :=
  if c = .white then [⟨b8, c6, none⟩, ⟨h6, f7, none⟩, ⟨f7, e8, none⟩, ⟨g8, f6, none⟩,
                     ⟨f7, f6, none⟩, ⟨f7, e6, none⟩]
  else [⟨b1, c3, none⟩, ⟨h3, f2, none⟩, ⟨f2, e1, none⟩, ⟨g1, f3, none⟩,
        ⟨f2, f3, none⟩, ⟨f2, e3, none⟩]

def survives (p : Position) (d : Move) : Bool :=
  okMove p d && last (applyMove p d)

def fourth (c : Color) (p : Position) (intact : Bool) (m : Move) : Bool :=
  let q := applyMove p m
  (if intact then preserves c p m || survives q (typical c m.toSq)
   else (options c).any (survives q)) || !okMove p m

def afterThree (c : Color) (p : Position) (d : Move) : Bool :=
  let q := applyMove p d
  let intact := q.enPassant.isNone && matchesBoard c q.board
  okMove p d && (attacks q).all (fourth c q intact)

def third (c : Color) (p : Position) (m : Move) : Bool :=
  let q := applyMove p m
  let d := if fork c q.board then flank c
    else if preserves c p m then middle c else reply c q
  afterThree c q d || !okMove p m

def check (c : Color) : Nat → Position → Bool
  | 0, p => (attacks p).all (third c p)
  | n+1, p =>
    if p.sideToMove = c then
      (attacks p).all fun m => check c n (applyMove p m) || !okMove p m
    else check c n (applyMove p (start p))

end SolveChess.Fifth
