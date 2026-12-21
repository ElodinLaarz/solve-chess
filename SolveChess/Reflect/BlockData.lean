import SolveChess.Reflect.Block
import SolveChess.Reflect.QuietData

/-! # Defenses against continuous checks exported by checks/quiet.py -/

namespace SolveChess.Reflect.Split.Develop.Block

open Square Finish.Quiet

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def defense0 : Tree := .fork [
  (⟨d8,h4,none⟩, ⟨h3,h4,none⟩, .fork [
    (⟨c5,f2,none⟩, ⟨g2,g3,none⟩, .fork [
      (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork [
        (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
      (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [
        (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork [])])]),
    (⟨c5,e7,none⟩, ⟨f3,g5,none⟩, .fork [
      (⟨e7,g5,none⟩, ⟨h4,g5,none⟩, .fork [
        (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork [
          (⟨g7,g5,none⟩, ⟨f4,e3,none⟩, .fork [])]),
        (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [
          (⟨g7,g5,none⟩, ⟨f4,e3,none⟩, .fork [])])])]),
    (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [
      (⟨c5,f2,none⟩, ⟨g2,g3,none⟩, .fork [
        (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork [])])])]),
  (⟨d7,d5,none⟩, ⟨g2,g4,none⟩, .fork [
    (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork [
      (⟨c8,g4,none⟩, ⟨h3,g4,none⟩, .fork [
        (⟨g8,f6,none⟩, ⟨g4,f3,none⟩, .fork []),
        (⟨g8,h6,none⟩, ⟨g4,f3,none⟩, .fork []),
        (⟨f7,f5,none⟩, ⟨g4,f3,none⟩, .fork []),
        (⟨h7,h5,none⟩, ⟨g4,f3,none⟩, .fork [])])]),
    (⟨c8,g4,none⟩, ⟨h3,g2,none⟩, .fork [
      (⟨g4,f3,none⟩, ⟨g2,f3,none⟩, .fork []),
      (⟨g4,h3,none⟩, ⟨g2,h3,none⟩, .fork [
        (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
        (⟨d8,d7,none⟩, ⟨h3,h4,none⟩, .fork [
          (⟨d7,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
          (⟨d7,g4,none⟩, ⟨h4,g4,none⟩, .fork [
            (⟨g8,f6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨g8,h6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨h7,h5,none⟩, ⟨g4,h3,none⟩, .fork [])]),
          (⟨d7,e7,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨e7,g5,none⟩, ⟨h4,g5,none⟩, .fork [
              (⟨c5,e7,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h3,none⟩, .fork [
              (⟨e7,a3,none⟩, ⟨b1,a3,none⟩, .fork []),
              (⟨e7,e3,none⟩, ⟨g5,f3,none⟩, .fork []),
              (⟨e7,e6,none⟩, ⟨g5,e6,none⟩, .fork []),
              (⟨e7,d7,none⟩, ⟨g5,e6,none⟩, .fork [])])]),
          (⟨d7,d8,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d8,g5,none⟩, ⟨h4,g5,none⟩, .fork [
              (⟨c5,e7,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h3,none⟩, .fork [
              (⟨d8,d7,none⟩, ⟨g5,e6,none⟩, .fork []),
              (⟨d8,c8,none⟩, ⟨g5,e6,none⟩, .fork [])])]),
          (⟨c5,f2,none⟩, ⟨h4,g5,none⟩, .fork [
            (⟨d7,g4,none⟩, ⟨g5,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨d7,f5,none⟩, ⟨g5,f5,none⟩, .fork [
              (⟨g8,h6,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g8,e7,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨f5,f4,none⟩, .fork [])]),
            (⟨d7,e7,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨e7,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
              (⟨e7,e5,none⟩, ⟨f3,e5,none⟩, .fork []),
              (⟨e7,g5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g4,none⟩, .fork [])]),
            (⟨d7,d8,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
              (⟨d8,g5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g4,none⟩, .fork [])]),
            (⟨f2,h4,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨d7,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨d7,f5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,h4,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,h4,none⟩, .fork [])]),
            (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨d7,a4,none⟩, ⟨f3,d4,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨d7,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨d7,d6,none⟩, ⟨f3,e5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨d7,a4,none⟩, ⟨f3,d4,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨d7,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨d7,d6,none⟩, ⟨f3,e5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])])]),
          (⟨c5,e7,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d7,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
            (⟨d7,g4,none⟩, ⟨h4,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨e7,g5,none⟩, ⟨h4,h5,none⟩, .fork [
              (⟨d7,h3,none⟩, ⟨f1,h3,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g5,none⟩, .fork [])])]),
          (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d7,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
            (⟨d7,g4,none⟩, ⟨h4,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h5,none⟩, .fork [
              (⟨d7,h3,none⟩, ⟨g5,h3,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,h6,none⟩, .fork [])])])]),
        (⟨d8,c8,none⟩, ⟨h3,h4,none⟩, .fork [
          (⟨c8,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
          (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork [
            (⟨g8,f6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨g8,h6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨h7,h5,none⟩, ⟨g4,h3,none⟩, .fork [])]),
          (⟨c8,d8,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d8,g5,none⟩, ⟨h4,g5,none⟩, .fork [
              (⟨c5,e7,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h3,none⟩, .fork [
              (⟨d8,d7,none⟩, ⟨g5,e6,none⟩, .fork []),
              (⟨d8,c8,none⟩, ⟨g5,e6,none⟩, .fork [])])]),
          (⟨c5,f2,none⟩, ⟨h4,g5,none⟩, .fork [
            (⟨c8,g4,none⟩, ⟨g5,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨c8,f5,none⟩, ⟨g5,f5,none⟩, .fork [
              (⟨g8,h6,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g8,e7,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨f5,f4,none⟩, .fork [])]),
            (⟨c8,d8,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
              (⟨d8,g5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g4,none⟩, .fork [])]),
            (⟨f2,h4,none⟩, ⟨g5,h4,none⟩, .fork [
              (⟨c8,h3,none⟩, ⟨f1,h3,none⟩, .fork []),
              (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork []),
              (⟨c8,d8,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨c8,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨c8,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨c8,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨c8,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])])]),
          (⟨c5,e7,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨c8,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
            (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨e7,g5,none⟩, ⟨h4,h5,none⟩, .fork [
              (⟨c8,h3,none⟩, ⟨f1,h3,none⟩, .fork []),
              (⟨c8,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g5,none⟩, .fork [])])]),
          (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨c8,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
            (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h5,none⟩, .fork [
              (⟨c8,h3,none⟩, ⟨g5,h3,none⟩, .fork []),
              (⟨c8,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,h6,none⟩, .fork [])])])])])]),
    (⟨f4,g3,none⟩, ⟨h3,g2,none⟩, .fork [
      (⟨c8,h3,none⟩, ⟨g2,h3,none⟩, .fork [
        (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
        (⟨d8,d7,none⟩, ⟨h3,g2,none⟩, .fork [
          (⟨d7,h3,none⟩, ⟨g2,h3,none⟩, .fork [])]),
        (⟨d8,c8,none⟩, ⟨h3,g2,none⟩, .fork [
          (⟨c8,h3,none⟩, ⟨g2,h3,none⟩, .fork [])])])])]),
  (⟨d7,d6,none⟩, ⟨g2,g4,none⟩, .fork [
    (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork [
      (⟨c8,g4,none⟩, ⟨h3,g4,none⟩, .fork [
        (⟨g8,f6,none⟩, ⟨g4,f3,none⟩, .fork []),
        (⟨g8,h6,none⟩, ⟨g4,f3,none⟩, .fork []),
        (⟨f7,f5,none⟩, ⟨g4,f3,none⟩, .fork []),
        (⟨h7,h5,none⟩, ⟨g4,f3,none⟩, .fork [])])]),
    (⟨c8,g4,none⟩, ⟨h3,g2,none⟩, .fork [
      (⟨g4,f3,none⟩, ⟨g2,f3,none⟩, .fork []),
      (⟨g4,h3,none⟩, ⟨g2,h3,none⟩, .fork [
        (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
        (⟨d8,d7,none⟩, ⟨h3,h4,none⟩, .fork [
          (⟨d7,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
          (⟨d7,g4,none⟩, ⟨h4,g4,none⟩, .fork [
            (⟨g8,f6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨g8,h6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨h7,h5,none⟩, ⟨g4,h3,none⟩, .fork [])]),
          (⟨d7,e7,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨e7,g5,none⟩, ⟨h4,g5,none⟩, .fork [
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h3,none⟩, .fork [
              (⟨e7,e3,none⟩, ⟨g5,f3,none⟩, .fork []),
              (⟨e7,e6,none⟩, ⟨g5,e6,none⟩, .fork []),
              (⟨e7,d7,none⟩, ⟨g5,e6,none⟩, .fork [])])]),
          (⟨d7,d8,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d8,g5,none⟩, ⟨h4,g5,none⟩, .fork [
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h3,none⟩, .fork [
              (⟨d8,d7,none⟩, ⟨g5,e6,none⟩, .fork []),
              (⟨d8,c8,none⟩, ⟨g5,e6,none⟩, .fork [])])]),
          (⟨c5,f2,none⟩, ⟨h4,g5,none⟩, .fork [
            (⟨d7,g4,none⟩, ⟨g5,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨d7,b5,none⟩, ⟨f3,e5,none⟩, .fork [
              (⟨b5,e5,none⟩, ⟨g5,g4,none⟩, .fork []),
              (⟨f2,h4,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨d7,f5,none⟩, ⟨g5,f5,none⟩, .fork [
              (⟨g8,h6,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g8,e7,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨f5,f4,none⟩, .fork [])]),
            (⟨d7,e7,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨e7,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
              (⟨e7,e5,none⟩, ⟨f3,e5,none⟩, .fork []),
              (⟨e7,g5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g4,none⟩, .fork [])]),
            (⟨d7,d8,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
              (⟨d8,g5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g4,none⟩, .fork [])]),
            (⟨f2,h4,none⟩, ⟨g5,h4,none⟩, .fork [
              (⟨d7,h3,none⟩, ⟨f1,h3,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨h4,g4,none⟩, .fork []),
              (⟨d7,e7,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨d7,d8,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨d7,a4,none⟩, ⟨f3,d4,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨d7,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨d7,a4,none⟩, ⟨f3,d4,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨d7,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])])]),
          (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d7,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
            (⟨d7,g4,none⟩, ⟨h4,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h5,none⟩, .fork [
              (⟨d7,h3,none⟩, ⟨g5,h3,none⟩, .fork []),
              (⟨d7,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,h6,none⟩, .fork [])])])]),
        (⟨d8,c8,none⟩, ⟨h3,h4,none⟩, .fork [
          (⟨c8,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
          (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork [
            (⟨g8,f6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨g8,h6,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
            (⟨h7,h5,none⟩, ⟨g4,h3,none⟩, .fork [])]),
          (⟨c8,d8,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨d8,g5,none⟩, ⟨h4,g5,none⟩, .fork [
              (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork []),
              (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h3,none⟩, .fork [
              (⟨d8,d7,none⟩, ⟨g5,e6,none⟩, .fork []),
              (⟨d8,c8,none⟩, ⟨g5,e6,none⟩, .fork [])])]),
          (⟨c5,f2,none⟩, ⟨h4,g5,none⟩, .fork [
            (⟨c8,g4,none⟩, ⟨g5,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨c8,f5,none⟩, ⟨g5,f5,none⟩, .fork [
              (⟨g8,h6,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g8,e7,none⟩, ⟨f5,f4,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨f5,f4,none⟩, .fork [])]),
            (⟨c8,d8,none⟩, ⟨g5,h5,none⟩, .fork [
              (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork []),
              (⟨d8,g5,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,g5,none⟩, .fork []),
              (⟨g7,g6,none⟩, ⟨h5,g4,none⟩, .fork [])]),
            (⟨f2,h4,none⟩, ⟨g5,h4,none⟩, .fork [
              (⟨c8,h3,none⟩, ⟨f1,h3,none⟩, .fork []),
              (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork []),
              (⟨c8,d8,none⟩, ⟨f3,g5,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨f7,f6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨c8,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨c8,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])]),
            (⟨h7,h6,none⟩, ⟨g5,f4,none⟩, .fork [
              (⟨c8,g4,none⟩, ⟨f4,g4,none⟩, .fork []),
              (⟨c8,f5,none⟩, ⟨f4,f5,none⟩, .fork []),
              (⟨f2,e3,none⟩, ⟨d2,e3,none⟩, .fork []),
              (⟨f2,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
              (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [])])]),
          (⟨g7,g5,none⟩, ⟨f3,g5,none⟩, .fork [
            (⟨c8,h3,none⟩, ⟨h4,h3,none⟩, .fork []),
            (⟨c8,g4,none⟩, ⟨h4,g4,none⟩, .fork [
              (⟨g8,f6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨g8,h6,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨f7,f5,none⟩, ⟨g4,f4,none⟩, .fork []),
              (⟨h7,h5,none⟩, ⟨g4,f4,none⟩, .fork [])]),
            (⟨c5,f2,none⟩, ⟨h4,h5,none⟩, .fork [
              (⟨c8,h3,none⟩, ⟨g5,h3,none⟩, .fork []),
              (⟨c8,g4,none⟩, ⟨h5,g4,none⟩, .fork []),
              (⟨g8,f6,none⟩, ⟨h5,h6,none⟩, .fork [])])])])])]),
    (⟨f4,g3,none⟩, ⟨h3,g3,none⟩, .fork [
      (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork [
        (⟨c5,f2,none⟩, ⟨g3,f2,none⟩, .fork [])]),
      (⟨d8,g5,none⟩, ⟨f3,g5,none⟩, .fork [
        (⟨c5,f2,none⟩, ⟨g3,f2,none⟩, .fork [])]),
      (⟨c5,f2,none⟩, ⟨g3,f2,none⟩, .fork [
        (⟨d8,h4,none⟩, ⟨f3,h4,none⟩, .fork [])])])])]

theorem needed0 : Needed plan0 := by
  apply both (t := defense0) (a := ⟨g3,h3,none⟩)
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply fork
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
            rfl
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
        rfl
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
        rfl
      rfl
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    rfl
  rfl

def defense1 : Tree := .fork [
  (⟨f5,f2,none⟩, ⟨g3,f2,none⟩, .fork [
    (⟨b4,e1,none⟩, ⟨d1,e1,none⟩, .fork [])]),
  (⟨f5,d3,none⟩, ⟨d1,d3,none⟩, .fork []),
  (⟨f5,f3,none⟩, ⟨g1,f3,none⟩, .fork []),
  (⟨f5,h3,none⟩, ⟨g1,h3,none⟩, .fork []),
  (⟨f5,f4,none⟩, ⟨c1,f4,none⟩, .fork [
    (⟨e5,f4,none⟩, ⟨g3,f3,none⟩, .fork [])]),
  (⟨f5,g4,none⟩, ⟨g3,g4,none⟩, .fork [
    (⟨g8,f6,none⟩, ⟨g4,h4,none⟩, .fork [
      (⟨g7,g5,none⟩, ⟨c1,g5,none⟩, .fork [])]),
    (⟨g8,h6,none⟩, ⟨g4,g3,none⟩, .fork [
      (⟨h6,f5,none⟩, ⟨g3,h3,none⟩, .fork [])]),
    (⟨d7,d5,none⟩, ⟨g4,g3,none⟩, .fork []),
    (⟨d7,d6,none⟩, ⟨g4,g3,none⟩, .fork []),
    (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
    (⟨h7,h5,none⟩, ⟨g4,f3,none⟩, .fork [
      (⟨e5,e4,none⟩, ⟨f3,e3,none⟩, .fork [
        (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])])])]),
  (⟨f5,g5,none⟩, ⟨c1,g5,none⟩, .fork []),
  (⟨f5,g6,none⟩, ⟨g3,f3,none⟩, .fork [
    (⟨g6,g2,none⟩, ⟨f3,g2,none⟩, .fork []),
    (⟨g6,d3,none⟩, ⟨d1,d3,none⟩, .fork [
      (⟨e5,e4,none⟩, ⟨d3,e4,none⟩, .fork [])]),
    (⟨g6,g3,none⟩, ⟨f3,g3,none⟩, .fork []),
    (⟨g6,e4,none⟩, ⟨f3,e4,none⟩, .fork [
      (⟨g8,f6,none⟩, ⟨e4,d3,none⟩, .fork [
        (⟨e5,e4,none⟩, ⟨d3,c4,none⟩, .fork [
          (⟨b7,b5,none⟩, ⟨c4,b4,none⟩, .fork []),
          (⟨d7,d5,none⟩, ⟨c4,b4,none⟩, .fork [])])]),
      (⟨d7,d5,none⟩, ⟨e4,e3,none⟩, .fork [
        (⟨b4,d2,none⟩, ⟨e3,d2,none⟩, .fork []),
        (⟨e5,d4,none⟩, ⟨d1,d4,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d4,d2,none⟩, .fork [])])]),
      (⟨f7,f5,none⟩, ⟨e4,d3,none⟩, .fork [
        (⟨e5,e4,none⟩, ⟨d3,e3,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork []),
          (⟨f5,f4,none⟩, ⟨e3,e4,none⟩, .fork [])])])]),
    (⟨g6,g4,none⟩, ⟨f3,g4,none⟩, .fork [
      (⟨g8,f6,none⟩, ⟨g4,h4,none⟩, .fork [
        (⟨g7,g5,none⟩, ⟨c1,g5,none⟩, .fork [])]),
      (⟨g8,h6,none⟩, ⟨g4,g3,none⟩, .fork [
        (⟨h6,f5,none⟩, ⟨g3,h3,none⟩, .fork [])]),
      (⟨d7,d5,none⟩, ⟨g4,g3,none⟩, .fork []),
      (⟨d7,d6,none⟩, ⟨g4,g3,none⟩, .fork []),
      (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
      (⟨h7,h5,none⟩, ⟨g4,f3,none⟩, .fork [
        (⟨e5,e4,none⟩, ⟨f3,e3,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])])])]),
    (⟨g6,f5,none⟩, ⟨f3,g3,none⟩, .fork [
      (⟨f5,f2,none⟩, ⟨g3,f2,none⟩, .fork [
        (⟨b4,e1,none⟩, ⟨d1,e1,none⟩, .fork [])]),
      (⟨f5,d3,none⟩, ⟨d1,d3,none⟩, .fork []),
      (⟨f5,f3,none⟩, ⟨g1,f3,none⟩, .fork []),
      (⟨f5,h3,none⟩, ⟨g1,h3,none⟩, .fork []),
      (⟨f5,f4,none⟩, ⟨c1,f4,none⟩, .fork [
        (⟨e5,f4,none⟩, ⟨g3,f3,none⟩, .fork [])]),
      (⟨f5,g4,none⟩, ⟨g3,g4,none⟩, .fork [
        (⟨g8,f6,none⟩, ⟨g4,f3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨f3,e3,none⟩, .fork [])]),
        (⟨g8,h6,none⟩, ⟨g4,f3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨f3,e4,none⟩, .fork [])]),
        (⟨d7,d5,none⟩, ⟨g4,g3,none⟩, .fork []),
        (⟨d7,d6,none⟩, ⟨g4,g3,none⟩, .fork []),
        (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
        (⟨h7,h5,none⟩, ⟨g4,f3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨f3,e4,none⟩, .fork [])])]),
      (⟨f5,g5,none⟩, ⟨c1,g5,none⟩, .fork []),
      (⟨f5,g6,none⟩, ⟨c1,g5,none⟩, .fork [
        (⟨g6,g5,none⟩, ⟨g3,h3,none⟩, .fork [
          (⟨g5,g2,none⟩, ⟨f1,g2,none⟩, .fork []),
          (⟨g5,e3,none⟩, ⟨g1,f3,none⟩, .fork []),
          (⟨g5,g3,none⟩, ⟨f2,g3,none⟩, .fork []),
          (⟨g5,g4,none⟩, ⟨h3,g4,none⟩, .fork []),
          (⟨g5,h4,none⟩, ⟨h3,h4,none⟩, .fork []),
          (⟨g5,f5,none⟩, ⟨g2,g4,none⟩, .fork []),
          (⟨g5,h5,none⟩, ⟨h3,g3,none⟩, .fork []),
          (⟨g5,h6,none⟩, ⟨h3,g3,none⟩, .fork []),
          (⟨d7,d5,none⟩, ⟨g2,g4,none⟩, .fork []),
          (⟨d7,d6,none⟩, ⟨g2,g4,none⟩, .fork [])]),
        (⟨g6,d3,none⟩, ⟨d1,d3,none⟩, .fork [])])]),
    (⟨g6,h5,none⟩, ⟨g2,g4,none⟩, .fork [
      (⟨h5,g4,none⟩, ⟨f3,g4,none⟩, .fork [
        (⟨g8,f6,none⟩, ⟨g4,f3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨f3,g2,none⟩, .fork [])]),
        (⟨g8,h6,none⟩, ⟨g4,f3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨f3,e4,none⟩, .fork [])]),
        (⟨d7,d5,none⟩, ⟨g4,g3,none⟩, .fork []),
        (⟨d7,d6,none⟩, ⟨g4,g3,none⟩, .fork []),
        (⟨f7,f5,none⟩, ⟨g4,h3,none⟩, .fork []),
        (⟨h7,h5,none⟩, ⟨g4,f3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨f3,e4,none⟩, .fork [])])]),
      (⟨h5,h3,none⟩, ⟨g1,h3,none⟩, .fork [
        (⟨e5,e4,none⟩, ⟨f3,g2,none⟩, .fork [])]),
      (⟨h5,f5,none⟩, ⟨g4,f5,none⟩, .fork [
        (⟨e5,e4,none⟩, ⟨f3,g2,none⟩, .fork [])]),
      (⟨e5,e4,none⟩, ⟨f3,e3,none⟩, .fork [
        (⟨h5,h3,none⟩, ⟨g1,h3,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])]),
        (⟨h5,g5,none⟩, ⟨f2,f4,none⟩, .fork [
          (⟨g5,f4,none⟩, ⟨e3,f4,none⟩, .fork []),
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork []),
          (⟨e4,f3,none⟩, ⟨e3,f3,none⟩, .fork [])]),
        (⟨h5,h6,none⟩, ⟨g4,g5,none⟩, .fork [
          (⟨h6,g5,none⟩, ⟨f2,f4,none⟩, .fork []),
          (⟨h6,h3,none⟩, ⟨g1,h3,none⟩, .fork []),
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])]),
        (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [
          (⟨h5,h3,none⟩, ⟨g1,h3,none⟩, .fork []),
          (⟨h5,g5,none⟩, ⟨f2,f4,none⟩, .fork []),
          (⟨h5,h6,none⟩, ⟨f2,f4,none⟩, .fork [])])])]),
    (⟨g6,c6,none⟩, ⟨e2,e4,none⟩, .fork [
      (⟨c6,e4,none⟩, ⟨f3,e4,none⟩, .fork [
        (⟨g8,f6,none⟩, ⟨e4,d3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨d3,e2,none⟩, .fork [])]),
        (⟨d7,d5,none⟩, ⟨e4,d3,none⟩, .fork [
          (⟨c8,f5,none⟩, ⟨d3,e2,none⟩, .fork []),
          (⟨e5,e4,none⟩, ⟨d3,e2,none⟩, .fork [])]),
        (⟨f7,f5,none⟩, ⟨e4,d3,none⟩, .fork [
          (⟨e5,e4,none⟩, ⟨d3,e2,none⟩, .fork [])])]),
      (⟨c6,c3,none⟩, ⟨b1,c3,none⟩, .fork []),
      (⟨c6,f6,none⟩, ⟨f3,e2,none⟩, .fork [
        (⟨f6,f2,none⟩, ⟨e2,f2,none⟩, .fork [
          (⟨b4,e1,none⟩, ⟨d1,e1,none⟩, .fork [])]),
        (⟨f6,f3,none⟩, ⟨g1,f3,none⟩, .fork []),
        (⟨f6,a6,none⟩, ⟨d1,d3,none⟩, .fork [
          (⟨a6,d3,none⟩, ⟨c2,d3,none⟩, .fork [])])])]),
    (⟨g6,f6,none⟩, ⟨f3,g3,none⟩, .fork [
      (⟨f6,f2,none⟩, ⟨g3,f2,none⟩, .fork [
        (⟨b4,e1,none⟩, ⟨d1,e1,none⟩, .fork [])]),
      (⟨f6,f3,none⟩, ⟨g1,f3,none⟩, .fork []),
      (⟨f6,f4,none⟩, ⟨c1,f4,none⟩, .fork [
        (⟨e5,f4,none⟩, ⟨g3,f3,none⟩, .fork [])]),
      (⟨f6,h4,none⟩, ⟨g3,h4,none⟩, .fork [
        (⟨b4,e7,none⟩, ⟨c1,g5,none⟩, .fork [
          (⟨e7,g5,none⟩, ⟨h4,g5,none⟩, .fork [])]),
        (⟨g7,g5,none⟩, ⟨c1,g5,none⟩, .fork [])]),
      (⟨f6,g5,none⟩, ⟨c1,g5,none⟩, .fork []),
      (⟨f6,g6,none⟩, ⟨c1,g5,none⟩, .fork [
        (⟨g6,g5,none⟩, ⟨g3,h3,none⟩, .fork [
          (⟨g5,g2,none⟩, ⟨f1,g2,none⟩, .fork []),
          (⟨g5,e3,none⟩, ⟨g1,f3,none⟩, .fork []),
          (⟨g5,g3,none⟩, ⟨f2,g3,none⟩, .fork []),
          (⟨g5,g4,none⟩, ⟨h3,g4,none⟩, .fork []),
          (⟨g5,h4,none⟩, ⟨h3,h4,none⟩, .fork []),
          (⟨g5,f5,none⟩, ⟨g2,g4,none⟩, .fork []),
          (⟨g5,h5,none⟩, ⟨h3,g3,none⟩, .fork []),
          (⟨g5,h6,none⟩, ⟨h3,g3,none⟩, .fork []),
          (⟨d7,d5,none⟩, ⟨g2,g4,none⟩, .fork []),
          (⟨d7,d6,none⟩, ⟨g2,g4,none⟩, .fork [])]),
        (⟨g6,d3,none⟩, ⟨d1,d3,none⟩, .fork [])])]),
    (⟨e5,e4,none⟩, ⟨f3,e3,none⟩, .fork [
      (⟨g6,g3,none⟩, ⟨f2,g3,none⟩, .fork [
        (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])]),
      (⟨g6,g5,none⟩, ⟨f2,f4,none⟩, .fork [
        (⟨g5,f4,none⟩, ⟨e3,f4,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork []),
          (⟨b4,d6,none⟩, ⟨f4,e4,none⟩, .fork []),
          (⟨g7,g5,none⟩, ⟨f4,e4,none⟩, .fork [])]),
        (⟨g5,g3,none⟩, ⟨h2,g3,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])]),
        (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [
          (⟨g5,f4,none⟩, ⟨e3,f4,none⟩, .fork []),
          (⟨g5,g3,none⟩, ⟨g1,f3,none⟩, .fork [])]),
        (⟨e4,f3,none⟩, ⟨e3,f2,none⟩, .fork [
          (⟨g5,g2,none⟩, ⟨f1,g2,none⟩, .fork []),
          (⟨g5,e3,none⟩, ⟨c1,e3,none⟩, .fork []),
          (⟨g5,g3,none⟩, ⟨h2,g3,none⟩, .fork []),
          (⟨g5,h4,none⟩, ⟨g2,g3,none⟩, .fork []),
          (⟨b4,e1,none⟩, ⟨d1,e1,none⟩, .fork [])])]),
      (⟨g6,h6,none⟩, ⟨f2,f4,none⟩, .fork [
        (⟨h6,f4,none⟩, ⟨e3,f4,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork []),
          (⟨b4,d6,none⟩, ⟨f4,e4,none⟩, .fork []),
          (⟨g7,g5,none⟩, ⟨f4,e4,none⟩, .fork [])]),
        (⟨h6,h3,none⟩, ⟨g1,h3,none⟩, .fork [
          (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])]),
        (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [
          (⟨h6,f4,none⟩, ⟨e3,f4,none⟩, .fork []),
          (⟨h6,h3,none⟩, ⟨g1,h3,none⟩, .fork [])]),
        (⟨e4,f3,none⟩, ⟨e3,f2,none⟩, .fork [
          (⟨h6,e3,none⟩, ⟨c1,e3,none⟩, .fork []),
          (⟨h6,h4,none⟩, ⟨g2,g3,none⟩, .fork []),
          (⟨b4,e1,none⟩, ⟨d1,e1,none⟩, .fork [])])]),
      (⟨b4,d2,none⟩, ⟨e3,d2,none⟩, .fork [
        (⟨g6,g5,none⟩, ⟨e2,e3,none⟩, .fork [
          (⟨g5,e3,none⟩, ⟨f2,e3,none⟩, .fork []),
          (⟨g5,a5,none⟩, ⟨b1,c3,none⟩, .fork [])]),
        (⟨g6,h6,none⟩, ⟨e2,e3,none⟩, .fork [
          (⟨h6,e3,none⟩, ⟨f2,e3,none⟩, .fork [])]),
        (⟨e4,e3,none⟩, ⟨d2,e1,none⟩, .fork [
          (⟨e3,f2,none⟩, ⟨e1,f2,none⟩, .fork [])])])])])]

theorem needed1 : Needed plan1 := by
  apply both (t := defense1) (a := ⟨f3,g3,none⟩)
  · as_aux_lemma => decide +kernel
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
    rfl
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
        rfl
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
          rfl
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
          rfl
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
      rfl
    rfl
  rfl

end SolveChess.Reflect.Split.Develop.Block
