import SolveChess.Reflect.Responses

/-! # A non-check that forces mate in both move orders

The tree comes from checks/family.py. The verified strategy starts
before the pawn move. It wins within five plies including that move. -/

namespace SolveChess.Reflect.Split.Develop.Finish.FamilyExample

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def push : Case :=
  ⟨⟨e2,e3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨e5,e4,none⟩, ⟨f3,f4,none⟩, ⟨d7,d5,none⟩], 2,
   [⟨b4,d6,none⟩, ⟨d8,d6,none⟩, ⟨d6,e5,none⟩, ⟨d6,f6,none⟩, ⟨d6,h6,none⟩, ⟨d8,h4,none⟩, ⟨h4,g4,none⟩, ⟨g7,g5,none⟩, ⟨d8,f6,none⟩, ⟨d8,g5,none⟩, ⟨g5,g4,none⟩], .fork [
     (⟨d1,e1,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨d1,e2,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨d1,f3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨d1,g4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨d1,h5,none⟩, ⟨d8,d6,none⟩, .fork [
       (⟨h5,e5,none⟩, ⟨d6,e5,none⟩, .mate),
       (⟨f4,g5,none⟩, ⟨d6,f6,none⟩, .mate)]),
     (⟨b1,a3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨b1,c3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨g1,e2,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨g1,f3,none⟩, ⟨d8,d6,none⟩, .fork [
       (⟨f3,e5,none⟩, ⟨d6,e5,none⟩, .mate),
       (⟨f4,g5,none⟩, ⟨d6,h6,none⟩, .mate)]),
     (⟨g1,h3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨c1,b2,none⟩, ⟨d8,h4,none⟩, .fork [
       (⟨d1,g4,none⟩, ⟨h4,g4,none⟩, .mate),
       (⟨g2,g4,none⟩, ⟨g7,g5,none⟩, .mate)]),
     (⟨c1,a3,none⟩, ⟨d8,h4,none⟩, .fork [
       (⟨d1,g4,none⟩, ⟨h4,g4,none⟩, .mate),
       (⟨g2,g4,none⟩, ⟨g7,g5,none⟩, .mate)]),
     (⟨f1,e2,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨f1,d3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨f1,c4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨f1,b5,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨f1,a6,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨a2,a3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨a2,a4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨c2,c3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨c2,c4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨d2,d3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨d2,d4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨f2,f3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨g2,g3,none⟩, ⟨d8,f6,none⟩, .mate),
     (⟨g2,g4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨h2,h3,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨h2,h4,none⟩, ⟨b4,d6,none⟩, .mate),
     (⟨f4,g3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨d1,g4,none⟩, ⟨g5,g4,none⟩, .mate)])]⟩

theorem checked : push.check = true := by decide +kernel

theorem both :
    Guard.Starts push.direct .black (Ranked.black [push]) 4 ∧
    Guard.Starts push.split .white (Ranked.white [push]) 4 :=
  Responses.win checked

end SolveChess.Reflect.Split.Develop.Finish.FamilyExample
