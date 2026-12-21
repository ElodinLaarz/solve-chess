import SolveChess.Contact.Policy
import SolveChess.BoundTable

/-! # Testing a proposed restriction on the defender's choices

A script specifies each attacking move. A blank slot gives the
defender every legal move satisfying the proposed restriction.
The test requires a nonempty choice at each such turn. It also
rejects any repeated position, so no draw by repetition is available.
-/

namespace SolveChess.Contact

open Horizon Square

abbrev Rule := Position → Move → Bool
abbrev Script := List (Option Move)

def choices (rule : Rule) (p : Position) : List Move :=
  (attacks p).filter fun m => rule p m && okMove p m

def novel (s : GameState) (m : Move) : Bool :=
  let key := positionKey (applyMove s.position m)
  s.history.all fun old => !Bounds.sameKey key old

def test (c : Color) (rule : Rule) : Script → GameState → Bool
  | [], s => !noMate c s.position
  | slot :: tail, s =>
    let follow := fun m => novel s m && test c rule tail (stepState s m)
    decide (s.halfMoveClock < 99) &&
      match slot with
      | some a => s.position.sideToMove == c && okMove s.position a && follow a
      | none =>
        let ds := choices rule s.position
        s.position.sideToMove == c.opponent && !ds.isEmpty && ds.all follow

def overload (c : Color) : Script :=
  match c with
  | .white =>
    [some ⟨b2, b4, none⟩, none, some ⟨b4, b5, none⟩, none, some ⟨e2, e4, none⟩, none,
     some ⟨f1, c4, none⟩, none, some ⟨g1, h3, none⟩, none, some ⟨h3, g5, none⟩, none,
     some ⟨d1, h5, none⟩, none, some ⟨h5, f7, none⟩, none, some ⟨c4, f7, none⟩]
  | .black =>
    [none, some ⟨b7, b5, none⟩, none, some ⟨b5, b4, none⟩, none, some ⟨e7, e5, none⟩, none,
     some ⟨f8, c5, none⟩, none, some ⟨g8, h6, none⟩, none, some ⟨h6, g4, none⟩, none,
     some ⟨d8, h4, none⟩, none, some ⟨h4, f2, none⟩, none, some ⟨c5, f2, none⟩]

end SolveChess.Contact
