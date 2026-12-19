import SolveChess.Reflect.Finish

/-! # Counterattacks exported by checks/finish.py -/

namespace SolveChess.Reflect.Split.Develop.Finish

open Square

def exit0 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit1 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit2 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit3 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit4 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit5 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit6 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit7 : Case where
  first := ⟨h2,h3,none⟩
  tail := [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩]
  depth := 1
  hints := [⟨h4,g3,none⟩]
  tree := .fork [
    (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]

def exit8 : Case where
  first := ⟨d2,d3,none⟩
  tail := [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,g5,none⟩]
  depth := 3
  hints := [⟨g8,f6,none⟩, ⟨g5,g4,none⟩, ⟨g4,f4,none⟩, ⟨e5,e4,none⟩, ⟨c6,e5,none⟩, ⟨g5,f4,none⟩]
  tree := .fork [
    (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
      (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
        (⟨f3,e3,none⟩, ⟨g4,f4,none⟩, .mate)])]),
    (⟨e3,f3,none⟩, ⟨e5,e4,none⟩, .fork [
      (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
        (⟨e4,f3,none⟩, ⟨c6,e5,none⟩, .mate)]),
      (⟨d3,e4,none⟩, ⟨c6,e5,none⟩, .mate)]),
    (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]

def exit9 : Case where
  first := ⟨d2,d3,none⟩
  tail := [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,g5,none⟩]
  depth := 2
  hints := [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩]
  tree := .fork [
    (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
      (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
    (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
      (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
    (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]

def exit10 : Case where
  first := ⟨d2,d3,none⟩
  tail := [⟨c1,g5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,g5,none⟩, ⟨d1,c1,none⟩, ⟨g5,c1,none⟩]
  depth := 0
  hints := []
  tree := .mate

def exit11 : Case where
  first := ⟨d2,d3,none⟩
  tail := [⟨c1,f4,none⟩, ⟨b8,c6,none⟩, ⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨e5,f4,none⟩]
  depth := 5
  hints := [⟨d8,f6,none⟩, ⟨d7,d5,none⟩, ⟨f6,h6,none⟩, ⟨f6,g5,none⟩, ⟨c6,e5,none⟩, ⟨f6,e5,none⟩, ⟨c6,d4,none⟩, ⟨b4,e7,none⟩, ⟨d7,d6,none⟩, ⟨g5,g4,none⟩, ⟨g8,f6,none⟩, ⟨c7,c5,none⟩, ⟨f6,d4,none⟩, ⟨d4,g4,none⟩, ⟨e5,g4,none⟩, ⟨g7,g6,none⟩, ⟨f6,e6,none⟩, ⟨d8,d6,none⟩]
  tree := .fork [
    (⟨e3,f4,none⟩, ⟨d8,f6,none⟩, .fork [
      (⟨f4,g4,none⟩, ⟨d7,d5,none⟩, .fork [
        (⟨g4,h5,none⟩, ⟨f6,h6,none⟩, .mate),
        (⟨g4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
          (⟨g3,f3,none⟩, ⟨c6,e5,none⟩, .mate)])]),
      (⟨f4,e4,none⟩, ⟨f6,e5,none⟩, .fork [
        (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .fork [
          (⟨f3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
            (⟨g4,h4,none⟩, ⟨b4,e7,none⟩, .mate)])])]),
      (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
        (⟨g3,h3,none⟩, ⟨d7,d6,none⟩, .fork [
          (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)]),
        (⟨g3,f3,none⟩, ⟨c6,e5,none⟩, .fork [
          (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
            (⟨e4,d4,none⟩, ⟨c7,c5,none⟩, .mate)])])]),
      (⟨f4,e3,none⟩, ⟨f6,d4,none⟩, .fork [
        (⟨e3,f3,none⟩, ⟨c6,e5,none⟩, .fork [
          (⟨f3,g3,none⟩, ⟨d4,g4,none⟩, .mate)])])]),
    (⟨e3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
      (⟨e4,f4,none⟩, ⟨d8,f6,none⟩, .fork [
        (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
          (⟨g3,f3,none⟩, ⟨c6,e5,none⟩, .mate)]),
        (⟨f4,e3,none⟩, ⟨f6,e5,none⟩, .fork [
          (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .mate)])]),
      (⟨e4,f3,none⟩, ⟨c6,e5,none⟩, .fork [
        (⟨f3,f4,none⟩, ⟨d8,f6,none⟩, .fork [
          (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .mate),
          (⟨f4,e3,none⟩, ⟨e5,g4,none⟩, .mate)])])]),
    (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
      (⟨f3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
        (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .mate),
        (⟨g4,f4,none⟩, ⟨d8,f6,none⟩, .fork [
          (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .mate),
          (⟨f4,e3,none⟩, ⟨f6,e5,none⟩, .mate)])]),
      (⟨f3,f4,none⟩, ⟨d8,f6,none⟩, .fork [
        (⟨f4,g4,none⟩, ⟨d7,d6,none⟩, .fork [
          (⟨g4,h5,none⟩, ⟨f6,h6,none⟩, .mate),
          (⟨g4,g3,none⟩, ⟨f6,g5,none⟩, .mate)]),
        (⟨f4,e4,none⟩, ⟨d7,d5,none⟩, .fork [
          (⟨e4,d5,none⟩, ⟨f6,e6,none⟩, .fork [
            (⟨d5,d4,none⟩, ⟨c7,c5,none⟩, .mate)]),
          (⟨e4,e3,none⟩, ⟨f6,e5,none⟩, .mate)]),
        (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
          (⟨g3,h3,none⟩, ⟨d7,d6,none⟩, .fork [
            (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)])]),
        (⟨f4,e3,none⟩, ⟨f6,e5,none⟩, .mate)]),
      (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
        (⟨e4,e5,none⟩, ⟨d8,d6,none⟩, .fork [
          (⟨e5,d4,none⟩, ⟨c7,c5,none⟩, .mate)]),
        (⟨e4,f4,none⟩, ⟨d8,f6,none⟩, .fork [
          (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .mate),
          (⟨f4,e3,none⟩, ⟨f6,e5,none⟩, .mate)]),
        (⟨e4,d4,none⟩, ⟨d8,f6,none⟩, .fork [
          (⟨d4,d5,none⟩, ⟨f6,e6,none⟩, .fork [
            (⟨d5,d4,none⟩, ⟨c7,c5,none⟩, .mate)])])])])]

def exit12 : Case where
  first := ⟨e2,e4,none⟩
  tail := [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨c6,d4,none⟩]
  depth := 2
  hints := [⟨d8,g5,none⟩, ⟨g5,f4,none⟩]
  tree := .fork [
    (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
      (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]

def exit13 : Case where
  first := ⟨d2,d4,none⟩
  tail := [⟨c1,g5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,g5,none⟩, ⟨d1,c1,none⟩, ⟨g5,c1,none⟩]
  depth := 0
  hints := []
  tree := .mate

def cases : List Case := [exit0, exit1, exit2, exit3, exit4, exit5, exit6, exit7, exit8, exit9, exit10, exit11, exit12, exit13]

end SolveChess.Reflect.Split.Develop.Finish
