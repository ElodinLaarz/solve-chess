import SolveChess.Reflect.Line

/-! # Mating replies found by checks/develop.py -/

namespace SolveChess.Reflect.Split.Develop

open Square

def batches : List (List Line) := [
[
  ⟨⟨f2,f3,none⟩, [⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨c2,c3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨b2,b3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f3,none⟩, [⟨a2,a3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f3,none⟩, [⟨a2,a4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨c2,c3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨a2,a3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨c2,c4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g4,none⟩, [⟨a2,a4,none⟩,⟨b8,c6,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g1,h3,none⟩, [⟨h3,f4,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g1,h3,none⟩, [⟨h3,g1,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g1,h3,none⟩, [⟨h3,g1,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g1,f3,none⟩, [⟨f3,e5,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g1,f3,none⟩, [⟨f3,e5,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨c3,b5,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨c3,b5,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨a1,b1,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨a1,b1,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨g2,g3,none⟩,⟨b8,c6,none⟩,⟨g3,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨g2,g3,none⟩,⟨b8,c6,none⟩,⟨g3,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨b2,b3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨b2,b3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,c3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,c3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,f5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨a3,c4,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,a3,none⟩, [⟨a3,c4,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨g2,g3,none⟩,⟨b8,c6,none⟩,⟨g3,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,a3,none⟩, [⟨g2,g3,none⟩,⟨b8,c6,none⟩,⟨g3,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨b2,b3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨b2,b3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b1,a3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b1,a3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,f5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨h2,h3,none⟩, [⟨g2,g3,none⟩,⟨b8,c6,none⟩,⟨g3,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨g2,g3,none⟩,⟨b8,c6,none⟩,⟨g3,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨b2,b3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,f5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b3,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b3,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨f8,b4,none⟩,⟨g3,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,f5,none⟩,⟨f8,b4,none⟩,⟨g3,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨e1,f2,none⟩,⟨b8,c6,none⟩,⟨f2,e1,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨d2,d3,none⟩, [⟨c1,d2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨d2,d3,none⟩, [⟨b1,d2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨c2,c3,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b3,none⟩, [⟨c1,a3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b2,b3,none⟩, [⟨c1,b2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨b2,b3,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨b2,b3,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f3,none⟩, [⟨a2,a3,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨d2,d4,none⟩, [⟨c1,d2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨d2,d4,none⟩, [⟨b1,d2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨c2,c4,none⟩, [⟨b1,c3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b2,b4,none⟩, [⟨c1,a3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b4,none⟩, [⟨c1,b2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨b4,b5,none⟩,⟨c6,b8,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨a2,a4,none⟩, [⟨b1,a3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨a2,a4,none⟩, [⟨a1,a3,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨a2,a4,none⟩, [⟨a1,a2,none⟩,⟨b8,c6,none⟩,⟨f2,f3,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f3,none⟩, [⟨a2,a4,none⟩,⟨b8,c6,none⟩,⟨a4,a5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨d2,c2,none⟩], ⟨c6,d4,none⟩, c2⟩],
[
  ⟨⟨d2,d3,none⟩, [⟨c1,d2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨d2,d3,none⟩, [⟨b1,d2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨c2,c3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨c2,c3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨d7,d6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b3,none⟩, [⟨c1,a3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b3,none⟩, [⟨c1,b2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b2,b3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨b2,b3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,f5,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨a2,a3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨a2,a3,none⟩, [⟨f2,f4,none⟩,⟨b8,c6,none⟩,⟨f4,e5,none⟩,⟨d7,d6,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩,⟨b8,c6,none⟩,⟨g5,g6,none⟩,⟨f8,b4,none⟩,⟨f2,f3,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩,⟨b8,c6,none⟩,⟨g5,g6,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨d2,d4,none⟩, [⟨c1,d2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨d2,d4,none⟩, [⟨b1,d2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨c2,c4,none⟩, [⟨b1,c3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨c2,c4,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g4,none⟩, [⟨c2,c4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b4,none⟩, [⟨c1,a3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨b2,b4,none⟩, [⟨c1,b2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨g2,g4,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨b4,b5,none⟩,⟨c6,b8,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨a2,a4,none⟩, [⟨b1,a3,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨a2,a4,none⟩, [⟨a1,a2,none⟩,⟨b8,c6,none⟩,⟨g2,g4,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨g2,g4,none⟩, [⟨a2,a4,none⟩,⟨b8,c6,none⟩,⟨a4,a5,none⟩,⟨f8,b4,none⟩,⟨f2,f4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩,⟨b8,c6,none⟩,⟨f2,e1,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩,⟨b8,c6,none⟩,⟨e5,e6,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩,⟨b8,c6,none⟩,⟨c2,c4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩,⟨b8,c6,none⟩,⟨b2,b4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩],
[
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩,⟨b8,c6,none⟩,⟨a2,a4,none⟩,⟨f8,b4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩,
  ⟨⟨f2,f4,none⟩, [⟨b2,b4,none⟩,⟨b8,c6,none⟩,⟨b4,b5,none⟩,⟨e5,f4,none⟩,⟨g2,g4,none⟩], ⟨d8,h4,none⟩, e1⟩]]

def lines := batches.flatten

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem batch {g : List Line} {gs : List (List Line)}
    (head : g.all lineOK = true) (tail : gs.all (fun r => r.all lineOK) = true) :
    (g :: gs).all (fun r => r.all lineOK) = true :=
  (Bool.and_eq_true _ _).mpr ⟨head, tail⟩

theorem passed : ∀ x ∈ lines, lineOK x = true := by
  have all : batches.all (fun g => g.all lineOK) = true := by
    unfold batches
    repeat' first | apply batch | as_aux_lemma => decide +kernel
  intro x mem
  obtain ⟨g, group, here⟩ := List.mem_flatten.mp mem
  exact List.all_eq_true.mp (List.all_eq_true.mp all g group) x here

theorem count : lines.length = 149 := by decide +kernel

end SolveChess.Reflect.Split.Develop
