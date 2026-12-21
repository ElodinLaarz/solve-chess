import SolveChess.Reflect.Queen

/-! # Paired counterattacks discovered by checks/counter.py -/

namespace SolveChess.Reflect.Split.Queen

open Square

private def line0 := row 1 [⟨d8, h4, none⟩]
private def line1 := row 3 [⟨d8, a5, none⟩, ⟨a5, b4, none⟩]
private def line2 := row 3 [⟨d8, b6, none⟩, ⟨b6, b4, none⟩]
private def line3 := row 3 [⟨d8, h4, none⟩, ⟨h4, g3, none⟩]
private def line4 := row 5 [⟨d8, a5, none⟩, ⟨a5, b4, none⟩, ⟨a5, b5, none⟩, ⟨b5, b4, none⟩,
   ⟨a5, c5, none⟩, ⟨f8, d6, none⟩]
private def line5 := row 5 [⟨d8, a5, none⟩, ⟨a5, b4, none⟩, ⟨a5, c5, none⟩, ⟨b8, d7, none⟩]
private def line6 := row 5 [⟨d8, a5, none⟩, ⟨a5, b4, none⟩, ⟨a5, c5, none⟩, ⟨f8, d6, none⟩]

/-- Batches keep each reduction within the kernel memory limit. -/
def groups : List (List Case) := [
[
  line0 a2 a3 a1 a2 f2 f3 g2 g4,
  line0 a2 a3 a1 a2 g2 g4 f2 f4],
[
  line0 a2 a3 g2 g4 f2 f4 b2 b4,
  line0 a2 a3 g2 g4 f2 f4 c2 c4],
[
  line0 a2 a3 g2 g4 f2 f4 f4 f5,
  line0 a2 a4 a1 a2 f2 f3 g2 g4],
[
  line0 a2 a4 a1 a2 g2 g4 f2 f4,
  line0 a2 a4 a1 a3 f2 f3 g2 g4],
[
  line0 a2 a4 b1 a3 f2 f3 g2 g4,
  line0 a2 a4 b1 a3 g2 g4 f2 f4],
[
  line0 b1 a3 a1 b1 f2 f3 g2 g4,
  line0 b1 a3 a1 b1 g2 g4 f2 f4],
[
  line0 b1 a3 b2 b3 g2 g4 f2 f4,
  line0 b1 a3 c2 c3 g2 g4 f2 f4],
[
  line0 b1 a3 f2 f3 b2 b3 g2 g4,
  line0 b1 a3 f2 f3 c2 c3 g2 g4],
[
  line0 b1 a3 f2 f3 g2 g4 a3 c4,
  line0 b1 a3 f2 f3 g2 g4 b2 b4],
[
  line0 b1 a3 f2 f3 g2 g4 c2 c4,
  line0 b1 a3 g2 g3 g3 g4 f2 f3],
[
  line0 b1 a3 g2 g3 g3 g4 f2 f4,
  line0 b1 a3 g2 g4 f2 f4 a3 c4],
[
  line0 b1 a3 g2 g4 f2 f4 b2 b4,
  line0 b1 a3 g2 g4 f2 f4 c2 c4],
[
  line0 b1 a3 g2 g4 f2 f4 f4 f5,
  line0 b1 a3 h2 h3 f2 f3 g2 g4],
[
  line0 b1 a3 h2 h3 g2 g4 f2 f4,
  line0 b1 c3 a1 b1 f2 f3 g2 g4],
[
  line0 b1 c3 a1 b1 g2 g4 f2 f4,
  line0 b1 c3 a2 a3 g2 g4 f2 f4],
[
  line0 b1 c3 b2 b3 g2 g4 f2 f4,
  line0 b1 c3 c3 a4 f2 f3 g2 g4],
[
  line0 b1 c3 c3 a4 g2 g4 f2 f4,
  line0 b1 c3 f2 f3 a2 a3 g2 g4],
[
  line0 b1 c3 f2 f3 b2 b3 g2 g4,
  line0 b1 c3 f2 f3 g2 g4 a2 a4],
[
  line0 b1 c3 f2 f3 g2 g4 b2 b4,
  line0 b1 c3 f2 f3 g2 g4 c3 b5],
[
  line0 b1 c3 f2 f3 g2 g4 c3 d5,
  line0 b1 c3 g2 g3 g3 g4 f2 f3],
[
  line0 b1 c3 g2 g3 g3 g4 f2 f4,
  line0 b1 c3 g2 g4 f2 f4 a2 a4],
[
  line0 b1 c3 g2 g4 f2 f4 b2 b4,
  line0 b1 c3 g2 g4 f2 f4 c3 b5],
[
  line0 b1 c3 g2 g4 f2 f4 c3 d5,
  line0 b1 c3 g2 g4 f2 f4 f4 f5],
[
  line0 b1 c3 h2 h3 f2 f3 g2 g4,
  line0 b1 c3 h2 h3 g2 g4 f2 f4],
[
  line0 b2 b3 a2 a3 g2 g4 f2 f4,
  line0 b2 b3 c1 a3 f2 f3 g2 g4],
[
  line0 b2 b3 c1 a3 g2 g4 f2 f4,
  line0 b2 b3 c1 b2 f2 f3 g2 g4],
[
  line0 b2 b3 c1 b2 g2 g4 f2 f4,
  line0 b2 b3 g2 g4 f2 f4 a2 a4],
[
  line0 b2 b3 g2 g4 f2 f4 c2 c4,
  line0 b2 b3 g2 g4 f2 f4 f4 f5],
[
  line0 b2 b4 c1 a3 f2 f3 g2 g4,
  line0 b2 b4 c1 a3 g2 g4 f2 f4],
[
  line0 b2 b4 c1 b2 f2 f3 g2 g4,
  line0 b2 b4 c1 b2 g2 g4 f2 f4],
[
  line0 c2 c3 a2 a3 g2 g4 f2 f4,
  line0 c2 c3 b2 b3 g2 g4 f2 f4],
[
  line0 c2 c3 g2 g4 f2 f4 a2 a4,
  line0 c2 c3 g2 g4 f2 f4 b2 b4],
[
  line0 c2 c3 g2 g4 f2 f4 f4 f5,
  line0 c2 c4 b1 c3 f2 f3 g2 g4],
[
  line0 c2 c4 b1 c3 g2 g4 f2 f4,
  line0 d2 d3 b1 d2 f2 f3 g2 g4],
[
  line0 d2 d3 b1 d2 g2 g4 f2 f4,
  line0 d2 d3 c1 d2 f2 f3 g2 g4],
[
  line0 d2 d3 c1 d2 g2 g4 f2 f4,
  line0 d2 d4 b1 d2 f2 f3 g2 g4],
[
  line0 d2 d4 b1 d2 g2 g4 f2 f4,
  line0 d2 d4 c1 d2 f2 f3 g2 g4],
[
  line0 d2 d4 c1 d2 g2 g4 f2 f4,
  line0 f2 f3 a2 a3 g2 g4 b2 b4],
[
  line0 f2 f3 a2 a3 g2 g4 c2 c4,
  line0 f2 f3 b2 b3 a2 a3 g2 g4],
[
  line0 f2 f3 b2 b3 g2 g4 a2 a4,
  line0 f2 f3 b2 b3 g2 g4 c2 c4],
[
  line0 f2 f3 c2 c3 a2 a3 g2 g4,
  line0 f2 f3 c2 c3 b2 b3 g2 g4],
[
  line0 f2 f3 c2 c3 g2 g4 a2 a4,
  line0 f2 f3 c2 c3 g2 g4 b2 b4],
[
  line0 f2 f3 e1 f2 f2 e1 g2 g4,
  line0 f2 f3 g2 g4 a2 a4 a4 a5],
[
  line0 f2 f3 g2 g4 b2 b4 a2 a4,
  line0 f2 f3 g2 g4 b2 b4 b4 b5],
[
  line0 f2 f3 g2 g4 c2 c4 a2 a4,
  line0 f2 f3 g2 g4 c2 c4 b2 b4],
[
  line0 f2 f3 g2 g4 c2 c4 c4 c5,
  line0 f2 f3 g2 g4 c2 c4 c4 d5],
[
  line0 f2 f3 g2 g4 g4 g5 g5 g6,
  line0 f2 f4 e1 f2 f2 e1 g2 g4],
[
  line0 g1 f3 f3 d4 f2 f3 g2 g4,
  line0 g1 f3 f3 d4 g2 g4 f2 f4],
[
  line0 g1 f3 f3 e5 f2 f3 g2 g4,
  line0 g1 f3 f3 e5 g2 g4 f2 f4],
[
  line0 g1 f3 f3 h4 f2 f3 g2 g4,
  line0 g1 f3 f3 h4 g2 g4 f2 f4],
[
  line0 g1 h3 h3 f4 f2 f3 g2 g4,
  line0 g1 h3 h3 g1 f2 f3 g2 g4],
[
  line0 g1 h3 h3 g1 g2 g4 f2 f4,
  line0 g2 g3 g3 g4 a2 a3 f2 f4],
[
  line0 g2 g3 g3 g4 b2 b3 f2 f4,
  line0 g2 g3 g3 g4 c2 c3 f2 f4],
[
  line0 g2 g3 g3 g4 f2 f3 a2 a3,
  line0 g2 g3 g3 g4 f2 f3 a2 a4],
[
  line0 g2 g3 g3 g4 f2 f3 b2 b3,
  line0 g2 g3 g3 g4 f2 f3 b2 b4],
[
  line0 g2 g3 g3 g4 f2 f3 c2 c3,
  line0 g2 g3 g3 g4 f2 f3 c2 c4],
[
  line0 g2 g3 g3 g4 f2 f4 a2 a4,
  line0 g2 g3 g3 g4 f2 f4 b2 b4],
[
  line0 g2 g3 g3 g4 f2 f4 c2 c4,
  line0 g2 g3 g3 g4 f2 f4 f4 f5],
[
  line0 g2 g4 f2 f4 a2 a4 a4 a5,
  line0 g2 g4 f2 f4 b2 b4 a2 a4],
[
  line0 g2 g4 f2 f4 b2 b4 b4 b5,
  line0 g2 g4 f2 f4 c2 c4 a2 a4],
[
  line0 g2 g4 f2 f4 c2 c4 b2 b4,
  line0 g2 g4 f2 f4 c2 c4 c4 c5],
[
  line0 g2 g4 f2 f4 c2 c4 c4 d5,
  line0 g2 g4 f2 f4 f4 f5 a2 a4],
[
  line0 g2 g4 f2 f4 f4 f5 b2 b4,
  line0 g2 g4 f2 f4 f4 f5 c2 c4],
[
  line0 g2 g4 f2 f4 f4 f5 f5 e6,
  line0 g2 g4 g4 g5 g5 g6 f2 f4],
[
  line0 h2 h3 a2 a3 g2 g4 f2 f4,
  line0 h2 h3 b2 b3 g2 g4 f2 f4],
[
  line0 h2 h3 c2 c3 g2 g4 f2 f4,
  line0 h2 h3 f2 f3 a2 a3 g2 g4],
[
  line0 h2 h3 f2 f3 b2 b3 g2 g4,
  line0 h2 h3 f2 f3 c2 c3 g2 g4],
[
  line0 h2 h3 f2 f3 g2 g4 a2 a4,
  line0 h2 h3 f2 f3 g2 g4 b2 b4],
[
  line0 h2 h3 f2 f3 g2 g4 c2 c4,
  line0 h2 h3 g2 g3 g3 g4 f2 f3],
[
  line0 h2 h3 g2 g3 g3 g4 f2 f4,
  line0 h2 h3 g2 g4 f2 f4 a2 a4],
[
  line0 h2 h3 g2 g4 f2 f4 b2 b4,
  line0 h2 h3 g2 g4 f2 f4 c2 c4],
[
  line0 h2 h3 g2 g4 f2 f4 f4 f5,
  line1 d2 d4 e1 d2 d2 c3 d1 d3],
[
  line2 d2 d3 e1 d2 d2 c3 c3 b3,
  line3 a2 a3 a1 a2 h2 h3 f2 f3],
[
  line3 a2 a3 a1 a2 h2 h3 f2 f4,
  line3 a2 a4 a1 a2 h2 h3 f2 f3],
[
  line3 a2 a4 a1 a2 h2 h3 f2 f4,
  line3 a2 a4 a1 a3 h2 h3 f2 f3],
[
  line3 a2 a4 b1 a3 h2 h3 f2 f3,
  line3 a2 a4 b1 a3 h2 h3 f2 f4],
[
  line3 b1 a3 a1 b1 h2 h3 f2 f3,
  line3 b1 a3 a1 b1 h2 h3 f2 f4],
[
  line3 b1 a3 h2 h3 b2 b3 f2 f4,
  line3 b1 a3 h2 h3 c2 c3 f2 f4],
[
  line3 b1 a3 h2 h3 f2 f3 a3 c4,
  line3 b1 a3 h2 h3 f2 f3 b2 b3],
[
  line3 b1 a3 h2 h3 f2 f3 b2 b4,
  line3 b1 a3 h2 h3 f2 f3 c2 c3],
[
  line3 b1 a3 h2 h3 f2 f3 c2 c4,
  line3 b1 a3 h2 h3 f2 f3 f3 f4],
[
  line3 b1 a3 h2 h3 f2 f4 a3 c4,
  line3 b1 a3 h2 h3 f2 f4 b2 b4],
[
  line3 b1 a3 h2 h3 f2 f4 c2 c4,
  line3 b1 a3 h2 h3 f2 f4 f4 f5],
[
  line3 b1 c3 a1 b1 h2 h3 f2 f3,
  line3 b1 c3 a1 b1 h2 h3 f2 f4],
[
  line3 b1 c3 c3 a4 h2 h3 f2 f3,
  line3 b1 c3 c3 a4 h2 h3 f2 f4],
[
  line3 b1 c3 h2 h3 a2 a3 f2 f4,
  line3 b1 c3 h2 h3 b2 b3 f2 f4],
[
  line3 b1 c3 h2 h3 f2 f3 a2 a3,
  line3 b1 c3 h2 h3 f2 f3 a2 a4],
[
  line3 b1 c3 h2 h3 f2 f3 b2 b3,
  line3 b1 c3 h2 h3 f2 f3 b2 b4],
[
  line3 b1 c3 h2 h3 f2 f3 c3 b5,
  line3 b1 c3 h2 h3 f2 f3 c3 d5],
[
  line3 b1 c3 h2 h3 f2 f3 f3 f4,
  line3 b1 c3 h2 h3 f2 f4 a2 a4],
[
  line3 b1 c3 h2 h3 f2 f4 b2 b4,
  line3 b1 c3 h2 h3 f2 f4 c3 b5],
[
  line3 b1 c3 h2 h3 f2 f4 c3 d5,
  line3 b1 c3 h2 h3 f2 f4 f4 f5],
[
  line3 b2 b3 c1 a3 h2 h3 f2 f3,
  line3 b2 b3 c1 a3 h2 h3 f2 f4],
[
  line3 b2 b3 c1 b2 h2 h3 f2 f3,
  line3 b2 b3 c1 b2 h2 h3 f2 f4],
[
  line3 b2 b4 c1 a3 h2 h3 f2 f3,
  line3 b2 b4 c1 a3 h2 h3 f2 f4],
[
  line3 b2 b4 c1 b2 h2 h3 f2 f3,
  line3 b2 b4 c1 b2 h2 h3 f2 f4],
[
  line3 c2 c4 b1 c3 h2 h3 f2 f3,
  line3 c2 c4 b1 c3 h2 h3 f2 f4],
[
  line3 d2 d3 b1 d2 h2 h3 f2 f3,
  line3 d2 d3 b1 d2 h2 h3 f2 f4],
[
  line3 d2 d3 c1 d2 h2 h3 f2 f3,
  line3 d2 d3 c1 d2 h2 h3 f2 f4],
[
  line3 d2 d4 b1 d2 h2 h3 f2 f3,
  line3 d2 d4 b1 d2 h2 h3 f2 f4],
[
  line3 d2 d4 c1 d2 h2 h3 f2 f3,
  line3 d2 d4 c1 d2 h2 h3 f2 f4],
[
  line3 f2 f3 e1 f2 f2 e1 h2 h3,
  line3 f2 f4 e1 f2 f2 e1 h2 h3],
[
  line3 g1 f3 f3 d4 h2 h3 f2 f3,
  line3 g1 f3 f3 d4 h2 h3 f2 f4],
[
  line3 g1 f3 f3 e5 h2 h3 f2 f3,
  line3 g1 f3 f3 e5 h2 h3 f2 f4],
[
  line3 g1 f3 f3 h4 h2 h3 f2 f3,
  line3 g1 f3 f3 h4 h2 h3 f2 f4],
[
  line3 g1 f3 h2 h3 f3 h2 f2 f3,
  line3 g1 f3 h2 h3 f3 h2 f2 f4],
[
  line3 g1 f3 h2 h4 f3 h2 f2 f3,
  line3 g1 f3 h2 h4 f3 h2 f2 f4],
[
  line3 g1 h3 h3 f4 h2 h3 f2 f3,
  line3 g1 h3 h3 g1 h2 h3 f2 f3],
[
  line3 g1 h3 h3 g1 h2 h3 f2 f4,
  line3 h2 h3 a2 a3 f2 f4 b2 b4],
[
  line3 h2 h3 a2 a3 f2 f4 c2 c4,
  line3 h2 h3 a2 a3 f2 f4 f4 f5],
[
  line3 h2 h3 b2 b3 a2 a3 f2 f4,
  line3 h2 h3 b2 b3 f2 f4 a2 a4],
[
  line3 h2 h3 b2 b3 f2 f4 c2 c4,
  line3 h2 h3 b2 b3 f2 f4 f4 f5],
[
  line3 h2 h3 c2 c3 a2 a3 f2 f4,
  line3 h2 h3 c2 c3 b2 b3 f2 f4],
[
  line3 h2 h3 c2 c3 f2 f4 a2 a4,
  line3 h2 h3 c2 c3 f2 f4 b2 b4],
[
  line3 h2 h3 c2 c3 f2 f4 f4 f5,
  line3 h2 h3 f2 f3 a2 a3 a3 a4],
[
  line3 h2 h3 f2 f3 a2 a3 b2 b4,
  line3 h2 h3 f2 f3 a2 a3 c2 c4],
[
  line3 h2 h3 f2 f3 a2 a4 a4 a5,
  line3 h2 h3 f2 f3 b2 b3 a2 a3],
[
  line3 h2 h3 f2 f3 b2 b3 a2 a4,
  line3 h2 h3 f2 f3 b2 b3 b3 b4],
[
  line3 h2 h3 f2 f3 b2 b3 c2 c4,
  line3 h2 h3 f2 f3 b2 b4 a2 a4],
[
  line3 h2 h3 f2 f3 b2 b4 b4 b5,
  line3 h2 h3 f2 f3 c2 c3 a2 a3],
[
  line3 h2 h3 f2 f3 c2 c3 a2 a4,
  line3 h2 h3 f2 f3 c2 c3 b2 b3],
[
  line3 h2 h3 f2 f3 c2 c3 b2 b4,
  line3 h2 h3 f2 f3 c2 c3 c3 c4],
[
  line3 h2 h3 f2 f3 c2 c4 a2 a4,
  line3 h2 h3 f2 f3 c2 c4 b2 b4],
[
  line3 h2 h3 f2 f3 c2 c4 c4 c5,
  line3 h2 h3 f2 f3 c2 c4 c4 d5],
[
  line3 h2 h3 f2 f3 f3 f4 a2 a3,
  line3 h2 h3 f2 f3 f3 f4 a2 a4],
[
  line3 h2 h3 f2 f3 f3 f4 b2 b3,
  line3 h2 h3 f2 f3 f3 f4 b2 b4],
[
  line3 h2 h3 f2 f3 f3 f4 c2 c3,
  line3 h2 h3 f2 f3 f3 f4 c2 c4],
[
  line3 h2 h3 f2 f3 f3 f4 f4 f5,
  line3 h2 h3 f2 f4 a2 a4 a4 a5],
[
  line3 h2 h3 f2 f4 b2 b4 a2 a4,
  line3 h2 h3 f2 f4 b2 b4 b4 b5],
[
  line3 h2 h3 f2 f4 c2 c4 a2 a4,
  line3 h2 h3 f2 f4 c2 c4 b2 b4],
[
  line3 h2 h3 f2 f4 c2 c4 c4 c5,
  line3 h2 h3 f2 f4 c2 c4 c4 d5],
[
  line3 h2 h3 f2 f4 f4 f5 a2 a4,
  line3 h2 h3 f2 f4 f4 f5 b2 b4],
[
  line3 h2 h3 f2 f4 f4 f5 c2 c4,
  line3 h2 h3 f2 f4 f4 f5 f5 e6],
[
  line3 h2 h3 h1 h2 h2 h1 f2 f3,
  line3 h2 h3 h1 h2 h2 h1 f2 f4],
[
  line3 h2 h4 h4 h5 h1 h4 f2 f3,
  line3 h2 h4 h4 h5 h1 h4 f2 f4],
[
  line4 d2 d3 e1 d2 d2 c3 c1 d2,
  line4 d2 d3 e1 d2 d2 c3 d1 d2],
[
  line4 d2 d3 e1 d2 d2 c3 d1 e1,
  line5 d2 d3 e1 d2 d2 c3 c1 f4],
[
  line5 d2 d3 e1 d2 d2 c3 f2 f4,
  line6 b1 a3 d2 d3 e1 d2 d2 c3],
[
  line6 d2 d3 e1 d2 d2 c3 b1 d2,
  line6 d2 d3 e1 d2 d2 c3 c1 e3],
[
  line6 d2 d3 e1 d2 d2 c3 c1 g5,
  line6 d2 d3 e1 d2 d2 c3 c1 h6],
[
  line6 d2 d3 e1 d2 d2 c3 e2 e3,
  line6 d2 d3 e1 d2 d2 c3 e2 e4],
[
  line6 d2 d3 e1 d2 d2 c3 f2 f3,
  line6 d2 d3 e1 d2 d2 c3 g2 g3],
[
  line6 d2 d3 e1 d2 d2 c3 g2 g4,
  line6 d2 d3 e1 d2 d2 c3 h2 h3],
[
  line6 d2 d3 e1 d2 d2 c3 h2 h4,
  line6 g1 f3 d2 d3 e1 d2 d2 c3],
[
  line6 g1 h3 d2 d3 e1 d2 d2 c3]]

def casesFound := groups.flatten

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem batch_cons {g : List Case} {gs : List (List Case)}
    (head : g.all check = true) (tail : gs.all (fun r => r.all check) = true) :
    (g :: gs).all (fun r => r.all check) = true :=
  (Bool.and_eq_true _ _).mpr ⟨head, tail⟩

theorem passed : ∀ x ∈ casesFound, check x = true := by
  have all : groups.all (fun g => g.all check) = true := by
    unfold groups
    repeat' first | apply batch_cons | as_aux_lemma => decide +kernel
  intro x mem
  obtain ⟨g, batch, here⟩ := List.mem_flatten.mp mem
  exact List.all_eq_true.mp (List.all_eq_true.mp all g batch) x here

end SolveChess.Reflect.Split.Queen
