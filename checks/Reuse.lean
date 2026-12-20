import SolveChess.Reflect.Reuse
import SolveChess.Examples

open SolveChess SolveChess.Square SolveChess.Bounds SolveChess.Horizon
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000

private def request := (endOf
    [⟨e2,e3,none⟩, ⟨e7,e5,none⟩, ⟨d1,g4,none⟩, ⟨b8,c6,none⟩,
     ⟨e1,e2,none⟩, ⟨d8,f6,none⟩, ⟨a2,a3,none⟩, ⟨f6,d8,none⟩,
     ⟨e2,e1,none⟩, ⟨e5,e4,none⟩, ⟨f2,f4,none⟩]).position
private def provider := (endOf
    [⟨e2,e3,none⟩, ⟨e7,e5,none⟩, ⟨d1,e2,none⟩, ⟨f8,b4,none⟩,
     ⟨e2,g4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a3,none⟩, ⟨b4,f8,none⟩,
     ⟨f2,f3,none⟩, ⟨e5,e4,none⟩, ⟨f3,f4,none⟩]).position

private def src := Table.ofList [⟨request,0⟩]
private def dst := Table.ofList [⟨provider,0⟩]

-- The retained row must cover both castling rights. The original
-- position also has a legal en passant capture.
example : okMove request ⟨e4,f3,none⟩ = true := by decide +kernel
example : okMove provider ⟨e4,f3,none⟩ = false := by decide +kernel
example : Reuse.castling dst request 0 = false := by decide +kernel
example : Reuse.hit src ⟨provider,0⟩ = false := by decide +kernel
example : Reuse.hit (.ofList [⟨provider,1⟩]) ⟨request,0⟩ = false := by decide +kernel
example : Reuse.copies request {request with enPassant := none} 99 = false := by decide +kernel
example : Reuse.copies request (Examples.queenEnding b6 .black) 0 = false := by decide +kernel

def bothChanges : Responses.Reduction src dst :=
  Reuse.transfer (by decide +kernel)

/-- info: 'bothChanges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bothChanges

/-- info: 'SolveChess.Rights.wins_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rights.wins_grant

/-- info: 'SolveChess.Reflect.Split.Develop.Reuse.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reuse.reduce

/-- info: 'SolveChess.Reflect.Split.Develop.Reuse.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.keep
