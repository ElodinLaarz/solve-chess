import SolveChess.Reflect.FinishProof

/-! # Branches exported by checks/quiet.py -/

namespace SolveChess.Reflect.Split.Develop.Finish.Quiet

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def plan0 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨b4,c5,none⟩, ⟨f2,g3,none⟩, ⟨e5,f4,none⟩], 7,
   [⟨d8,f6,none⟩, ⟨f6,g6,none⟩, ⟨g6,g5,none⟩, ⟨g5,f5,none⟩, ⟨c5,f2,none⟩, ⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g6,g4,none⟩, ⟨g8,f6,none⟩, ⟨g6,e4,none⟩, ⟨e4,g4,none⟩, ⟨b8,c6,none⟩, ⟨g4,d4,none⟩, ⟨d4,f2,none⟩, ⟨g4,e4,none⟩, ⟨f6,h5,none⟩, ⟨g6,f5,none⟩, ⟨f6,d5,none⟩, ⟨g5,f4,none⟩, ⟨d5,f4,none⟩, ⟨d7,d6,none⟩, ⟨f5,f2,none⟩, ⟨g6,h6,none⟩, ⟨f4,d4,none⟩, ⟨g6,e6,none⟩, ⟨g6,h5,none⟩, ⟨h5,h4,none⟩, ⟨f6,d6,none⟩, ⟨c8,e6,none⟩, ⟨c5,b4,none⟩, ⟨d6,a6,none⟩, ⟨a6,c4,none⟩, ⟨f6,a6,none⟩, ⟨g8,h6,none⟩, ⟨g4,f5,none⟩, ⟨f6,f5,none⟩, ⟨f5,g4,none⟩, ⟨c8,g4,none⟩, ⟨d8,d6,none⟩, ⟨d8,d7,none⟩, ⟨d7,g4,none⟩, ⟨g7,g6,none⟩, ⟨c5,f8,none⟩, ⟨g4,h3,none⟩, ⟨c5,e7,none⟩, ⟨h7,h6,none⟩, ⟨h6,g5,none⟩, ⟨d6,f6,none⟩, ⟨f6,f2,none⟩, ⟨d6,h6,none⟩], .fork [
     (⟨g3,f4,none⟩, ⟨d8,f6,none⟩, .fork [
       (⟨f4,g3,none⟩, ⟨f6,g6,none⟩, .fork [
         (⟨f3,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f5,none⟩, .fork [
             (⟨f3,g3,none⟩, ⟨c5,f2,none⟩, .mate)]),
           (⟨g3,h3,none⟩, ⟨d7,d5,none⟩, .fork [
             (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)])]),
         (⟨g3,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate),
           (⟨h3,h4,none⟩, ⟨g6,g4,none⟩, .mate)]),
         (⟨g3,f4,none⟩, ⟨g8,f6,none⟩, .fork [
           (⟨d1,e1,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨b1,a3,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨b1,c3,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨b8,c6,none⟩, .mate)]),
           (⟨f3,e1,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨f3,g1,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨f3,d4,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e3,none⟩, ⟨g4,d4,none⟩, .fork [
               (⟨e3,f3,none⟩, ⟨d4,f2,none⟩, .mate)]),
             (⟨f4,e5,none⟩, ⟨g4,e4,none⟩, .mate)]),
           (⟨f3,h4,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨f3,e5,none⟩, ⟨f6,h5,none⟩, .fork [
             (⟨f4,f3,none⟩, ⟨g6,f5,none⟩, .mate)]),
           (⟨f3,g5,none⟩, ⟨f6,d5,none⟩, .fork [
             (⟨f4,f3,none⟩, ⟨g6,f5,none⟩, .fork [
               (⟨f3,g3,none⟩, ⟨c5,f2,none⟩, .mate)]),
             (⟨f4,g3,none⟩, ⟨g6,g5,none⟩, .fork [
               (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
               (⟨g3,h3,none⟩, ⟨d5,f4,none⟩, .mate)]),
             (⟨f4,g4,none⟩, ⟨d7,d6,none⟩, .fork [
               (⟨g4,f3,none⟩, ⟨g6,f5,none⟩, .fork [
                 (⟨f3,g3,none⟩, ⟨f5,f2,none⟩, .mate)]),
               (⟨g4,g3,none⟩, ⟨g6,g5,none⟩, .fork [
                 (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate)]),
               (⟨g4,h4,none⟩, ⟨c5,f2,none⟩, .fork [
                 (⟨g2,g3,none⟩, ⟨g6,h6,none⟩, .mate)])]),
             (⟨f4,e5,none⟩, ⟨g6,g5,none⟩, .fork [
               (⟨e5,e4,none⟩, ⟨g5,f4,none⟩, .fork [
                 (⟨e4,d5,none⟩, ⟨f4,d4,none⟩, .mate),
                 (⟨e4,d3,none⟩, ⟨f4,d4,none⟩, .mate)])])]),
           (⟨h1,g1,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨a2,a3,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨a2,a4,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨b2,b3,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨b2,b4,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨c2,c3,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨c2,c4,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨d2,d3,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨b8,c6,none⟩, .mate)]),
           (⟨d2,d4,none⟩, ⟨f6,d5,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g6,e6,none⟩, .mate)]),
           (⟨e2,e3,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g4,e4,none⟩, .mate)]),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨g2,g3,none⟩, ⟨g6,e4,none⟩, .fork [
             (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)]),
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g4,e4,none⟩, .mate)]),
           (⟨h2,h3,none⟩, ⟨f6,d5,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g6,e6,none⟩, .mate)]),
           (⟨h2,h4,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g4,e4,none⟩, .mate)]),
           (⟨f4,e5,none⟩, ⟨g6,e4,none⟩, .mate)]),
         (⟨g3,h4,none⟩, ⟨c5,f2,none⟩, .fork [
           (⟨g2,g3,none⟩, ⟨g6,h6,none⟩, .fork [
             (⟨h4,g4,none⟩, ⟨d7,d5,none⟩, .mate)]),
           (⟨h4,h3,none⟩, ⟨g6,h5,none⟩, .fork [
             (⟨f3,h4,none⟩, ⟨h5,h4,none⟩, .mate)])])]),
       (⟨f4,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,d5,none⟩, ⟨f6,d6,none⟩, .fork [
           (⟨d5,c4,none⟩, ⟨c8,e6,none⟩, .fork [
             (⟨c4,c3,none⟩, ⟨c5,b4,none⟩, .mate),
             (⟨c4,b5,none⟩, ⟨d6,a6,none⟩, .fork [
               (⟨b5,c5,none⟩, ⟨a6,c4,none⟩, .mate)])]),
           (⟨d5,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨f6,a6,none⟩, .fork [
           (⟨c2,c4,none⟩, ⟨a6,c4,none⟩, .mate),
           (⟨d3,c3,none⟩, ⟨a6,c4,none⟩, .mate)])]),
       (⟨f4,g4,none⟩, ⟨g8,h6,none⟩, .fork [
         (⟨g4,g3,none⟩, ⟨f6,g6,none⟩, .fork [
           (⟨f3,g5,none⟩, ⟨g6,g5,none⟩, .fork [
             (⟨g3,f3,none⟩, ⟨g5,g4,none⟩, .mate),
             (⟨g3,h3,none⟩, ⟨g5,g4,none⟩, .mate)]),
           (⟨g3,h3,none⟩, ⟨g6,g4,none⟩, .mate),
           (⟨g3,f4,none⟩, ⟨g6,g4,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g4,f5,none⟩, .mate)]),
           (⟨g3,h4,none⟩, ⟨g6,g4,none⟩, .mate)]),
         (⟨g4,h3,none⟩, ⟨f6,f5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨f5,g4,none⟩, .mate),
           (⟨h3,g3,none⟩, ⟨f5,g4,none⟩, .mate),
           (⟨h3,h4,none⟩, ⟨f5,g4,none⟩, .mate)]),
         (⟨g4,h5,none⟩, ⟨f6,f5,none⟩, .fork [
           (⟨f3,g5,none⟩, ⟨f5,g4,none⟩, .mate),
           (⟨h5,h4,none⟩, ⟨f5,g4,none⟩, .mate)])])]),
     (⟨g3,h3,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨g2,g4,none⟩, ⟨c8,g4,none⟩, .fork [
         (⟨h3,g4,none⟩, ⟨g8,h6,none⟩, .fork [
           (⟨g4,f4,none⟩, ⟨c5,f2,none⟩, .fork [
             (⟨d1,e1,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨b1,a3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨b1,c3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f3,e1,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f3,g1,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f3,d4,none⟩, ⟨d8,f6,none⟩, .fork [
               (⟨d4,f5,none⟩, ⟨f6,f5,none⟩, .mate)]),
             (⟨f3,h4,none⟩, ⟨d8,f6,none⟩, .fork [
               (⟨h4,f5,none⟩, ⟨f6,f5,none⟩, .mate)]),
             (⟨f3,e5,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f3,g5,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f1,g2,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f1,h3,none⟩, ⟨d8,f6,none⟩, .fork [
               (⟨h3,f5,none⟩, ⟨f6,f5,none⟩, .mate)]),
             (⟨h1,g1,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨a2,a3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨a2,a4,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨b2,b3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨b2,b4,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨c2,c3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨c2,c4,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨d2,d3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨d2,d4,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨e2,e3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨e2,e4,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨h2,h3,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨h2,h4,none⟩, ⟨d8,f6,none⟩, .mate),
             (⟨f4,e5,none⟩, ⟨d8,d6,none⟩, .mate)]),
           (⟨g4,h3,none⟩, ⟨d8,d7,none⟩, .fork [
             (⟨h3,g2,none⟩, ⟨d7,g4,none⟩, .mate),
             (⟨h3,h4,none⟩, ⟨d7,g4,none⟩, .mate)]),
           (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
             (⟨h5,h6,none⟩, ⟨c5,f8,none⟩, .mate)])]),
         (⟨h3,g2,none⟩, ⟨g4,h3,none⟩, .fork [
           (⟨g2,h3,none⟩, ⟨d8,d7,none⟩, .fork [
             (⟨h3,g2,none⟩, ⟨d7,g4,none⟩, .mate),
             (⟨h3,h4,none⟩, ⟨c5,e7,none⟩, .fork [
               (⟨f3,g5,none⟩, ⟨h7,h6,none⟩, .fork [
                 (⟨d1,e1,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨b1,a3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨b1,c3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨f1,g2,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨f1,h3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨h1,g1,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨a2,a3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨a2,a4,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨b2,b3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨b2,b4,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨c2,c3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨c2,c4,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨d2,d3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨d2,d4,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨e2,e3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨e2,e4,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨h2,h3,none⟩, ⟨h6,g5,none⟩, .mate),
                 (⟨h4,h5,none⟩, ⟨h6,g5,none⟩, .mate)]),
               (⟨h4,h5,none⟩, ⟨g7,g6,none⟩, .mate)])])])])]),
     (⟨g3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨g4,f4,none⟩, ⟨d8,d6,none⟩, .fork [
         (⟨f3,e5,none⟩, ⟨d6,f6,none⟩, .fork [
           (⟨f4,g3,none⟩, ⟨f6,f2,none⟩, .mate)]),
         (⟨f4,g5,none⟩, ⟨d6,h6,none⟩, .mate)]),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .mate)])]⟩

def plan1 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨g5,f5,none⟩], 5,
   [⟨f5,f4,none⟩, ⟨f4,d4,none⟩, ⟨f5,g6,none⟩, ⟨g6,g5,none⟩, ⟨g5,f4,none⟩, ⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g8,f6,none⟩, ⟨g6,e4,none⟩, ⟨e4,g4,none⟩, ⟨g6,g4,none⟩, ⟨g4,f4,none⟩, ⟨g6,f5,none⟩, ⟨f6,g4,none⟩, ⟨f5,g4,none⟩, ⟨e5,e4,none⟩, ⟨g4,e4,none⟩, ⟨f6,d5,none⟩, ⟨g6,e6,none⟩, ⟨b4,e7,none⟩, ⟨g5,h4,none⟩], .fork [
     (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
     (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]),
     (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
         (⟨g3,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)])]),
       (⟨g3,f3,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨d1,e1,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨d1,d2,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨d1,d3,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
         (⟨b1,d2,none⟩, ⟨g6,f5,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨f6,g4,none⟩, .mate),
           (⟨f3,g3,none⟩, ⟨f5,g4,none⟩, .mate)]),
         (⟨b1,a3,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨b1,c3,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,f4,none⟩, .fork [
             (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)])]),
         (⟨g1,h3,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨c1,d2,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨c1,e3,none⟩, ⟨g6,g4,none⟩, .mate),
         (⟨c1,f4,none⟩, ⟨e5,e4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨f6,g4,none⟩, .mate)]),
         (⟨c1,g5,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨c1,h6,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨a2,a3,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨a2,a4,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨b2,b3,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨c2,c3,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨c2,c4,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨e2,e3,none⟩, ⟨g6,g4,none⟩, .mate),
         (⟨e2,e4,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨g2,g3,none⟩, ⟨g6,e4,none⟩, .mate),
         (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨h2,h3,none⟩, ⟨e5,e4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨f6,d5,none⟩, .mate),
           (⟨f3,f4,none⟩, ⟨f6,d5,none⟩, .fork [
             (⟨f4,e5,none⟩, ⟨g6,e6,none⟩, .mate)])]),
         (⟨h2,h4,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨d4,e5,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨d4,d5,none⟩, ⟨g6,e4,none⟩, .fork [
           (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
         (⟨f3,e3,none⟩, ⟨g6,e4,none⟩, .mate)]),
       (⟨g3,h3,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate),
         (⟨h3,h4,none⟩, ⟨g6,g4,none⟩, .mate)]),
       (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
         (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]⟩

def group0 := [plan0, plan1]

private theorem group0_ok : group0.all Case.check = true := by
  apply one
  · refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
    · as_aux_lemma => decide +kernel
    apply fork
    · as_aux_lemma => decide +kernel
    apply cons
    · as_aux_lemma => decide +kernel
    · apply fork
      · as_aux_lemma => decide +kernel
      apply cons
      · as_aux_lemma => decide +kernel
      · apply fork
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · apply fork
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · apply fork
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            rfl
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          rfl
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        rfl
      apply cons
      · as_aux_lemma => decide +kernel
      · apply fork
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        rfl
      apply cons
      · as_aux_lemma => decide +kernel
      · apply fork
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        rfl
      rfl
    apply cons
    · as_aux_lemma => decide +kernel
    · apply fork
      · as_aux_lemma => decide +kernel
      apply cons
      · as_aux_lemma => decide +kernel
      · apply fork
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · apply fork
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · apply fork
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            rfl
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          rfl
        apply cons
        · as_aux_lemma => decide +kernel
        · apply fork
          · as_aux_lemma => decide +kernel
          apply cons
          · as_aux_lemma => decide +kernel
          · apply fork
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            apply cons
            · as_aux_lemma => decide +kernel
            · apply fork
              · as_aux_lemma => decide +kernel
              apply cons
              · as_aux_lemma => decide +kernel
              · apply fork
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                apply cons
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                rfl
              apply cons
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
              rfl
            rfl
          rfl
        rfl
      rfl
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    rfl
  apply one
  · refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
    · as_aux_lemma => decide +kernel
    apply fork
    · as_aux_lemma => decide +kernel
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    apply cons
    · as_aux_lemma => decide +kernel
    · apply fork
      · as_aux_lemma => decide +kernel
      apply cons
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      apply cons
      · as_aux_lemma => decide +kernel
      · apply fork
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        rfl
      apply cons
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      apply cons
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      rfl
    rfl
  rfl

def plans := [group0].flatten

theorem passed : plans.all Case.check = true := by
  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,
    group0_ok, List.all_nil, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Finish.Quiet
