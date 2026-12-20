import Loop0
import Loop1
import Loop2
import Loop3
import SolveChess.Reflect.ReplayParts

namespace SolveChess.Loop
open Square Replay

def root0 : Part.Site :=
  ⟨4, ⟨d2,d3,none⟩,
    [⟨c1,d2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩,
     ⟨d8,h4,none⟩, ⟨e1,e2,none⟩],
    2,
    [⟨c6,d4,none⟩, ⟨e2,e3,none⟩, ⟨d4,f5,none⟩, ⟨e4,f5,none⟩, ⟨b4,c5,none⟩,
     ⟨e3,e2,none⟩, ⟨h4,f2,none⟩]⟩

def root1 : Part.Site :=
  ⟨4, ⟨g1,f3,none⟩,
    [⟨f3,h4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f1,h3,none⟩,
     ⟨c6,b8,none⟩, ⟨f2,f4,none⟩],
    0,
    [⟨d8,h4,none⟩, ⟨e1,f1,none⟩, ⟨h4,h3,none⟩, ⟨f1,f2,none⟩, ⟨h3,h4,none⟩,
     ⟨f2,e3,none⟩, ⟨h4,h3,none⟩, ⟨e3,e4,none⟩, ⟨g8,f6,none⟩, ⟨e4,e5,none⟩,
     ⟨b8,c6,none⟩, ⟨e5,f5,none⟩, ⟨h3,g4,none⟩]⟩

def root2 : Part.Site :=
  ⟨4, ⟨e2,e3,none⟩,
    [⟨d1,h5,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,d3,none⟩,
     ⟨e5,e4,none⟩, ⟨d3,c4,none⟩],
    1,
    [⟨d7,d5,none⟩, ⟨c4,b5,none⟩, ⟨c6,d4,none⟩, ⟨b5,a4,none⟩, ⟨d8,d7,none⟩,
     ⟨f1,b5,none⟩, ⟨d7,b5,none⟩]⟩

def root3 : Part.Site :=
  ⟨4, ⟨c2,c3,none⟩,
    [⟨d1,a4,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,c5,none⟩, ⟨c1,g5,none⟩,
     ⟨d8,g5,none⟩, ⟨c3,c4,none⟩],
    0,
    [⟨g5,c1,none⟩, ⟨a4,d1,none⟩, ⟨c5,b4,none⟩, ⟨b1,d2,none⟩, ⟨b4,d2,none⟩]⟩

end SolveChess.Loop
