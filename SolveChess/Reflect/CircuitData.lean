import SolveChess.Reflect.Circuit

/-! # Checking circuits from checks/circuit.py -/

namespace SolveChess.Reflect.Split.Develop.Circuit

open Square

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

def plan0 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩],
   [⟨f2,f4,none⟩, ⟨g5,f4,none⟩], 5, .fork [
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate),
     (⟨e3,f3,none⟩, ⟨g5,f5,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
           (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
             (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
         (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .back),
         (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
         (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
           (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
             (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
           (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
             (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]),
     (⟨e3,e4,none⟩, ⟨g5,g4,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨g4,f4,none⟩, .fork [
         (⟨e4,d5,none⟩, ⟨f4,d4,none⟩, .mate)]),
       (⟨f2,f4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .mate),
         (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
       (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .fork [
         (⟨e5,d5,none⟩, ⟨g4,d4,none⟩, .mate)]),
       (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate),
       (⟨e4,d5,none⟩, ⟨g4,d4,none⟩, .mate)])]⟩

private theorem ok0 : plan0.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan1 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩],
   [⟨f2,f4,none⟩, ⟨g5,f4,none⟩], 5, .fork [
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate),
     (⟨e3,f3,none⟩, ⟨g5,f5,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
           (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
             (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
         (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .back),
         (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
         (⟨g3,h4,none⟩, ⟨f8,e7,none⟩, .fork [
           (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
             (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
           (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
             (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]),
     (⟨e3,e4,none⟩, ⟨g5,g4,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨g4,f4,none⟩, .fork [
         (⟨e4,d5,none⟩, ⟨g8,f6,none⟩, .mate)]),
       (⟨f2,f4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .mate),
         (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
       (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .fork [
         (⟨e5,d5,none⟩, ⟨g4,e6,none⟩, .mate)]),
       (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate),
       (⟨e4,d5,none⟩, ⟨g4,e6,none⟩, .fork [
         (⟨d5,e4,none⟩, ⟨e6,g4,none⟩, .back)])])]⟩

private theorem ok1 : plan1.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan2 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨g5,f5,none⟩],
   [⟨c1,f4,none⟩, ⟨f5,f4,none⟩], 4, .fork [
     (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
     (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
     (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
         (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
       (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .back),
       (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
       (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
         (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]⟩

private theorem ok2 : plan2.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan3 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨g5,f6,none⟩],
   [⟨c1,f4,none⟩, ⟨f6,f4,none⟩], 4, .fork [
     (⟨c1,f4,none⟩, ⟨f6,f4,none⟩, .mate),
     (⟨f3,e3,none⟩, ⟨f6,f4,none⟩, .mate),
     (⟨f3,g3,none⟩, ⟨f6,g6,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
         (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
       (⟨g3,f3,none⟩, ⟨g6,f6,none⟩, .back),
       (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
       (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
         (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])]),
     (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,d5,none⟩, ⟨f6,e6,none⟩, .fork [
         (⟨d5,e4,none⟩, ⟨e6,f5,none⟩, .fork [
           (⟨e4,e3,none⟩, ⟨f5,f4,none⟩, .mate),
           (⟨e4,d5,none⟩, ⟨f5,e6,none⟩, .back)])]),
       (⟨e4,e3,none⟩, ⟨f6,f4,none⟩, .mate)]),
     (⟨f3,g4,none⟩, ⟨f6,g6,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨g4,f3,none⟩, ⟨g6,f5,none⟩, .fork [
           (⟨g5,f4,none⟩, ⟨f5,f4,none⟩, .mate),
           (⟨f3,e3,none⟩, ⟨f6,g4,none⟩, .mate),
           (⟨f3,g3,none⟩, ⟨f5,g4,none⟩, .mate)]),
         (⟨g4,g3,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
           (⟨g3,h3,none⟩, ⟨g5,g4,none⟩, .mate)]),
         (⟨g4,h3,none⟩, ⟨g6,f5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨f5,g4,none⟩, .mate),
           (⟨h3,g3,none⟩, ⟨f5,g4,none⟩, .mate),
           (⟨h3,h4,none⟩, ⟨f5,g4,none⟩, .mate)]),
         (⟨g4,h4,none⟩, ⟨g6,h5,none⟩, .fork [
           (⟨h4,g3,none⟩, ⟨h5,g4,none⟩, .mate)])]),
       (⟨g4,f3,none⟩, ⟨g6,f6,none⟩, .back),
       (⟨g4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate),
         (⟨h3,h4,none⟩, ⟨g6,g4,none⟩, .mate)]),
       (⟨g4,h4,none⟩, ⟨b4,e7,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
         (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]⟩

private theorem ok3 : plan3.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan4 : Plan :=
  ⟨⟨c2,c3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d1,b3,none⟩, ⟨g5,c1,none⟩],
   [⟨b3,d1,none⟩, ⟨c1,b1,none⟩, ⟨g1,h3,none⟩, ⟨b4,c3,none⟩], 5, .fork [
     (⟨b3,d1,none⟩, ⟨b4,c3,none⟩, .fork [
       (⟨b1,c3,none⟩, ⟨c1,c3,none⟩, .fork [
         (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .fork [
           (⟨d2,c1,none⟩, ⟨a1,c1,none⟩, .mate),
           (⟨d2,d1,none⟩, ⟨a1,c3,none⟩, .fork [
             (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .back)])])]),
       (⟨b1,d2,none⟩, ⟨c3,d2,none⟩, .mate)])]⟩

private theorem ok4 : plan4.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan5 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩],
   [⟨f2,f4,none⟩, ⟨g5,f4,none⟩], 5, .fork [
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate),
     (⟨e3,f3,none⟩, ⟨g5,f5,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
           (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
             (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
         (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .back),
         (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
         (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
           (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
             (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
           (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
             (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]),
     (⟨e3,e4,none⟩, ⟨g5,g4,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨g4,f4,none⟩, .fork [
         (⟨e4,d5,none⟩, ⟨g8,f6,none⟩, .mate)]),
       (⟨f2,f4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .mate),
         (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
       (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .fork [
         (⟨e5,d5,none⟩, ⟨g4,e6,none⟩, .mate)]),
       (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate),
       (⟨e4,d5,none⟩, ⟨g4,e6,none⟩, .fork [
         (⟨d5,e4,none⟩, ⟨e6,g4,none⟩, .back)])])]⟩

private theorem ok5 : plan5.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan6 : Plan :=
  ⟨⟨b1,c3,none⟩, [⟨e2,e3,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,d3,none⟩, ⟨d7,d5,none⟩, ⟨f1,e2,none⟩, ⟨e5,e4,none⟩],
   [⟨c3,e4,none⟩, ⟨d8,h4,none⟩, ⟨d1,e1,none⟩, ⟨h4,e4,none⟩], 3, .fork [
     (⟨c3,e4,none⟩, ⟨c6,e5,none⟩, .fork [
       (⟨d3,d4,none⟩, ⟨e5,c6,none⟩, .fork [
         (⟨d4,d3,none⟩, ⟨c6,e5,none⟩, .back)])])]⟩

private theorem ok6 : plan6.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan7 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨g5,f5,none⟩],
   [⟨c1,f4,none⟩, ⟨f5,f4,none⟩], 4, .fork [
     (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
     (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
     (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
         (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
       (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .back),
       (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
       (⟨g3,h4,none⟩, ⟨f8,e7,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
         (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]⟩

private theorem ok7 : plan7.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan8 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨g5,f6,none⟩],
   [⟨c1,f4,none⟩, ⟨f6,f4,none⟩], 4, .fork [
     (⟨c1,f4,none⟩, ⟨f6,f4,none⟩, .mate),
     (⟨f3,e3,none⟩, ⟨f6,f4,none⟩, .mate),
     (⟨f3,g3,none⟩, ⟨f6,g6,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
         (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
       (⟨g3,f3,none⟩, ⟨g6,f6,none⟩, .back),
       (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
       (⟨g3,h4,none⟩, ⟨f8,e7,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
         (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])]),
     (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,d5,none⟩, ⟨f6,e6,none⟩, .fork [
         (⟨d5,e4,none⟩, ⟨e6,f5,none⟩, .fork [
           (⟨e4,e3,none⟩, ⟨f5,f4,none⟩, .mate),
           (⟨e4,d5,none⟩, ⟨f5,e6,none⟩, .back)])]),
       (⟨e4,e3,none⟩, ⟨f6,f4,none⟩, .mate)]),
     (⟨f3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f6,g6,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate)]),
         (⟨g3,f3,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
         (⟨g3,h4,none⟩, ⟨g6,g4,none⟩, .mate)]),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .mate)])]⟩

private theorem ok8 : plan8.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan9 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨g5,f5,none⟩, ⟨f3,g3,none⟩, ⟨f5,g6,none⟩],
   [⟨c1,g5,none⟩, ⟨g6,g5,none⟩, ⟨g3,f3,none⟩, ⟨g5,f4,none⟩], 3, .fork [
     (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
       (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
       (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
     (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .back)]),
     (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
     (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
       (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])]⟩

private theorem ok9 : plan9.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan10 : Plan :=
  ⟨⟨f2,f3,none⟩, [⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨f8,c5,none⟩, ⟨d2,d4,none⟩, ⟨h4,d4,none⟩, ⟨f2,e1,none⟩, ⟨d4,f2,none⟩],
   [⟨e1,d2,none⟩, ⟨f2,g1,none⟩, ⟨d1,e1,none⟩, ⟨g1,d4,none⟩], 2, .fork [
     (⟨e1,d2,none⟩, ⟨f2,e3,none⟩, .fork [
       (⟨d2,e1,none⟩, ⟨e3,f2,none⟩, .back)])]⟩

private theorem ok10 : plan10.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan11 : Plan :=
  ⟨⟨c2,c3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d1,a4,none⟩, ⟨g5,c1,none⟩],
   [⟨a4,d1,none⟩, ⟨c1,b1,none⟩, ⟨g1,h3,none⟩, ⟨b4,c3,none⟩], 5, .fork [
     (⟨a4,d1,none⟩, ⟨b4,c3,none⟩, .fork [
       (⟨b1,c3,none⟩, ⟨c1,c3,none⟩, .fork [
         (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .fork [
           (⟨d2,c1,none⟩, ⟨a1,c1,none⟩, .mate),
           (⟨d2,d1,none⟩, ⟨a1,c3,none⟩, .fork [
             (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .back)])])]),
       (⟨b1,d2,none⟩, ⟨c3,d2,none⟩, .mate)])]⟩

private theorem ok11 : plan11.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan12 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩, ⟨c3,c4,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩],
   [⟨f2,f4,none⟩, ⟨g5,f4,none⟩], 5, .fork [
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate),
     (⟨e3,f3,none⟩, ⟨g5,f5,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate),
       (⟨f3,g3,none⟩, ⟨f5,g6,none⟩, .fork [
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
           (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .fork [
             (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .back)])]),
         (⟨g3,f3,none⟩, ⟨g6,f5,none⟩, .back),
         (⟨g3,h3,none⟩, ⟨g6,h5,none⟩, .fork [
           (⟨h3,g3,none⟩, ⟨h5,g6,none⟩, .back)]),
         (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
           (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
             (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)]),
           (⟨h4,h3,none⟩, ⟨d7,d5,none⟩, .fork [
             (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)])])])]),
     (⟨e3,e4,none⟩, ⟨g5,g4,none⟩, .fork [
       (⟨c1,f4,none⟩, ⟨g4,f4,none⟩, .fork [
         (⟨e4,d5,none⟩, ⟨f4,d4,none⟩, .mate)]),
       (⟨f2,f4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .mate),
         (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
       (⟨e4,e5,none⟩, ⟨b8,c6,none⟩, .fork [
         (⟨e5,d5,none⟩, ⟨g4,d4,none⟩, .mate)]),
       (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate),
       (⟨e4,d5,none⟩, ⟨g4,d4,none⟩, .mate)])]⟩

private theorem ok12 : plan12.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan13 : Plan :=
  ⟨⟨c2,c3,none⟩, [⟨d2,d4,none⟩, ⟨b8,c6,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d1,b3,none⟩, ⟨g5,c1,none⟩],
   [⟨b3,d1,none⟩, ⟨c1,b1,none⟩, ⟨g1,h3,none⟩, ⟨b4,c3,none⟩], 5, .fork [
     (⟨b3,d1,none⟩, ⟨b4,c3,none⟩, .fork [
       (⟨b1,c3,none⟩, ⟨c1,c3,none⟩, .fork [
         (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .fork [
           (⟨d2,c1,none⟩, ⟨a1,c1,none⟩, .mate),
           (⟨d2,d1,none⟩, ⟨a1,c3,none⟩, .fork [
             (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .back)])])]),
       (⟨b1,d2,none⟩, ⟨c3,d2,none⟩, .mate)])]⟩

private theorem ok13 : plan13.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan14 : Plan :=
  ⟨⟨c2,c3,none⟩, [⟨d2,d4,none⟩, ⟨b8,c6,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d1,d3,none⟩, ⟨g5,c1,none⟩],
   [⟨d3,d1,none⟩, ⟨c1,b1,none⟩, ⟨g1,h3,none⟩, ⟨b4,c3,none⟩], 5, .fork [
     (⟨d3,d1,none⟩, ⟨b4,c3,none⟩, .fork [
       (⟨b1,c3,none⟩, ⟨c1,c3,none⟩, .fork [
         (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .fork [
           (⟨d2,c1,none⟩, ⟨a1,c1,none⟩, .mate),
           (⟨d2,d1,none⟩, ⟨a1,c3,none⟩, .fork [
             (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .back)])])]),
       (⟨b1,d2,none⟩, ⟨c3,d2,none⟩, .mate)])]⟩

private theorem ok14 : plan14.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan15 : Plan :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,d3,none⟩, ⟨e5,e4,none⟩, ⟨d3,e4,none⟩, ⟨g8,f6,none⟩, ⟨e4,e3,none⟩, ⟨d8,e7,none⟩],
   [⟨e3,d3,none⟩, ⟨e7,e5,none⟩, ⟨c2,c4,none⟩, ⟨e5,e4,none⟩], 5, .fork [
     (⟨e3,d3,none⟩, ⟨e7,e4,none⟩, .fork [
       (⟨d3,c4,none⟩, ⟨e4,d5,none⟩, .fork [
         (⟨c4,b4,none⟩, ⟨b8,c6,none⟩, .fork [
           (⟨b4,a3,none⟩, ⟨d5,a5,none⟩, .fork [
             (⟨a3,b3,none⟩, ⟨a5,b4,none⟩, .mate)]),
           (⟨b4,c3,none⟩, ⟨f6,e4,none⟩, .fork [
             (⟨c3,d3,none⟩, ⟨d5,d4,none⟩, .mate)]),
           (⟨b4,a4,none⟩, ⟨d5,c4,none⟩, .fork [
             (⟨b2,b4,none⟩, ⟨c4,b4,none⟩, .mate),
             (⟨a4,a3,none⟩, ⟨c4,b4,none⟩, .mate)])]),
         (⟨c4,d3,none⟩, ⟨d5,e4,none⟩, .back)])]),
     (⟨e3,f3,none⟩, ⟨e7,e4,none⟩, .fork [
       (⟨f3,g3,none⟩, ⟨e4,g4,none⟩, .mate)]),
     (⟨e3,f4,none⟩, ⟨e7,e4,none⟩, .fork [
       (⟨f4,g3,none⟩, ⟨e4,g4,none⟩, .mate),
       (⟨f4,g5,none⟩, ⟨e4,g4,none⟩, .mate)])]⟩

private theorem ok15 : plan15.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan16 : Plan :=
  ⟨⟨c2,c3,none⟩, [⟨d2,d4,none⟩, ⟨b8,c6,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d1,a4,none⟩, ⟨g5,c1,none⟩],
   [⟨a4,d1,none⟩, ⟨c1,b1,none⟩, ⟨g1,h3,none⟩, ⟨b4,c3,none⟩], 5, .fork [
     (⟨a4,d1,none⟩, ⟨b4,c3,none⟩, .fork [
       (⟨b1,c3,none⟩, ⟨c1,c3,none⟩, .fork [
         (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .fork [
           (⟨d2,c1,none⟩, ⟨a1,c1,none⟩, .mate),
           (⟨d2,d1,none⟩, ⟨a1,c3,none⟩, .fork [
             (⟨d1,d2,none⟩, ⟨c3,a1,none⟩, .back)])])]),
       (⟨b1,d2,none⟩, ⟨c3,d2,none⟩, .mate)])]⟩

private theorem ok16 : plan16.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan17 : Plan :=
  ⟨⟨a2,a3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨c6,d4,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨d1,e2,none⟩, ⟨g5,c1,none⟩],
   [⟨e2,d1,none⟩, ⟨c1,b2,none⟩, ⟨d1,c1,none⟩, ⟨b2,c1,none⟩], 4, .fork [
     (⟨e2,d1,none⟩, ⟨d4,c2,none⟩, .fork [
       (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .fork [
         (⟨e2,e1,none⟩, ⟨d4,c2,none⟩, .fork [
           (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .back)])])])]⟩

private theorem ok17 : plan17.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan18 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨f1,g2,none⟩, ⟨f8,b4,none⟩, ⟨g2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,f1,none⟩, ⟨h4,g4,none⟩, ⟨e2,e3,none⟩, ⟨g4,d1,none⟩],
   [⟨f1,g2,none⟩, ⟨g8,f6,none⟩, ⟨g2,g3,none⟩, ⟨d1,g4,none⟩], 2, .fork [
     (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
       (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])]⟩

private theorem ok18 : plan18.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan19 : Plan :=
  ⟨⟨a2,a3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨c6,d4,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨d1,f3,none⟩, ⟨g5,c1,none⟩],
   [⟨f3,d1,none⟩, ⟨c1,b2,none⟩, ⟨d1,c1,none⟩, ⟨b2,c1,none⟩], 4, .fork [
     (⟨f3,d1,none⟩, ⟨d4,c2,none⟩, .fork [
       (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .fork [
         (⟨e2,e1,none⟩, ⟨d4,c2,none⟩, .fork [
           (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .back)])])])]⟩

private theorem ok19 : plan19.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan20 : Plan :=
  ⟨⟨b2,b4,none⟩, [⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,f6,none⟩, ⟨f3,g3,none⟩, ⟨f6,f4,none⟩],
   [⟨g3,h3,none⟩, ⟨f4,f3,none⟩, ⟨h3,h4,none⟩, ⟨b4,e7,none⟩], 4, .fork [
     (⟨g3,h3,none⟩, ⟨f4,h6,none⟩, .fork [
       (⟨d1,h5,none⟩, ⟨h6,h5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h5,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨c6,d4,none⟩, .mate),
           (⟨g3,h3,none⟩, ⟨g5,h5,none⟩, .back)])]),
       (⟨h3,g3,none⟩, ⟨h6,f4,none⟩, .back),
       (⟨h3,g4,none⟩, ⟨h6,f4,none⟩, .fork [
         (⟨g4,h3,none⟩, ⟨f4,h6,none⟩, .back),
         (⟨g4,h5,none⟩, ⟨g8,f6,none⟩, .mate)])])]⟩

private theorem ok20 : plan20.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan21 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨f1,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩, ⟨e2,f1,none⟩, ⟨g4,d1,none⟩],
   [⟨f1,g2,none⟩, ⟨d1,h5,none⟩, ⟨c4,f1,none⟩, ⟨h5,g4,none⟩], 2, .fork [
     (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
       (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])]⟩

private theorem ok21 : plan21.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan22 : Plan :=
  ⟨⟨c2,c4,none⟩, [⟨d1,c2,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨b8,c6,none⟩, ⟨e1,e2,none⟩, ⟨g8,f6,none⟩, ⟨e2,f3,none⟩, ⟨c6,d4,none⟩],
   [⟨f3,e3,none⟩, ⟨d8,e7,none⟩, ⟨c2,d3,none⟩, ⟨f6,g4,none⟩], 4, .fork [
     (⟨f3,e3,none⟩, ⟨f6,g4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .fork [
         (⟨d3,e3,none⟩, ⟨f2,g4,none⟩, .fork [
           (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .back)])])]),
     (⟨f3,g3,none⟩, ⟨f6,h5,none⟩, .fork [
       (⟨g3,h3,none⟩, ⟨h5,f4,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨d8,g5,none⟩, .mate),
         (⟨h3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
           (⟨g4,g3,none⟩, ⟨d8,g5,none⟩, .mate)])]),
       (⟨g3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
           (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])])]⟩

private theorem ok22 : plan22.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan23 : Plan :=
  ⟨⟨b1,a3,none⟩, [⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨g8,f6,none⟩, ⟨a3,c4,none⟩, ⟨c6,d4,none⟩],
   [⟨f3,g3,none⟩, ⟨d7,d5,none⟩, ⟨d1,e1,none⟩, ⟨f6,h5,none⟩], 5, .fork [
     (⟨f3,e3,none⟩, ⟨f6,d5,none⟩, .fork [
       (⟨e4,d5,none⟩, ⟨d8,g5,none⟩, .fork [
         (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
           (⟨e3,d3,none⟩, ⟨f4,f5,none⟩, .fork [
             (⟨d3,e3,none⟩, ⟨f5,f4,none⟩, .back)])]),
         (⟨e3,d3,none⟩, ⟨g5,f5,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨f5,g5,none⟩, .back)]),
         (⟨e3,e4,none⟩, ⟨g5,f5,none⟩, .fork [
           (⟨e4,e3,none⟩, ⟨f5,g5,none⟩, .back)])]),
       (⟨e3,d3,none⟩, ⟨d5,f4,none⟩, .fork [
         (⟨d3,e3,none⟩, ⟨f4,d5,none⟩, .back)])]),
     (⟨f3,g3,none⟩, ⟨f6,e4,none⟩, .fork [
       (⟨g3,h3,none⟩, ⟨e4,g5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨g5,e4,none⟩, .back),
         (⟨h3,g4,none⟩, ⟨h7,h5,none⟩, .fork [
           (⟨g4,g3,none⟩, ⟨d4,f5,none⟩, .mate),
           (⟨g4,h4,none⟩, ⟨d4,f5,none⟩, .mate)]),
         (⟨h3,h4,none⟩, ⟨g5,f3,none⟩, .fork [
           (⟨h4,g3,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,h3,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,g4,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,h5,none⟩, ⟨d8,h4,none⟩, .mate)])]),
       (⟨g3,g4,none⟩, ⟨d8,g5,none⟩, .fork [
         (⟨g4,h3,none⟩, ⟨e4,f2,none⟩, .mate)])])]⟩

private theorem ok23 : plan23.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan24 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨d1,b3,none⟩, ⟨g8,f6,none⟩, ⟨e2,f3,none⟩, ⟨c6,d4,none⟩],
   [⟨f3,e3,none⟩, ⟨d8,e7,none⟩, ⟨b3,d3,none⟩, ⟨f6,g4,none⟩], 4, .fork [
     (⟨f3,e3,none⟩, ⟨f6,g4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .fork [
         (⟨d3,e3,none⟩, ⟨f2,g4,none⟩, .fork [
           (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .back)])])]),
     (⟨f3,g3,none⟩, ⟨f6,e4,none⟩, .fork [
       (⟨g3,h3,none⟩, ⟨e4,g5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨g5,e4,none⟩, .back),
         (⟨h3,g4,none⟩, ⟨h7,h5,none⟩, .fork [
           (⟨g4,g3,none⟩, ⟨d4,f5,none⟩, .mate),
           (⟨g4,h4,none⟩, ⟨d4,f5,none⟩, .mate)]),
         (⟨h3,h4,none⟩, ⟨g5,f3,none⟩, .fork [
           (⟨h4,g3,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,h3,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,g4,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,h5,none⟩, ⟨d8,h4,none⟩, .mate)])]),
       (⟨g3,g4,none⟩, ⟨d8,g5,none⟩, .fork [
         (⟨g4,h3,none⟩, ⟨g5,h5,none⟩, .mate)])])]⟩

private theorem ok24 : plan24.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan25 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨e2,f3,none⟩, ⟨g8,f6,none⟩, ⟨d1,a4,none⟩, ⟨c6,d4,none⟩],
   [⟨f3,e3,none⟩, ⟨d8,e7,none⟩, ⟨f1,d3,none⟩, ⟨f6,g4,none⟩], 4, .fork [
     (⟨f3,e3,none⟩, ⟨f6,g4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .fork [
         (⟨d3,e3,none⟩, ⟨f2,g4,none⟩, .fork [
           (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .back)])])]),
     (⟨f3,g3,none⟩, ⟨f6,e4,none⟩, .fork [
       (⟨g3,h3,none⟩, ⟨e4,g5,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨g5,e4,none⟩, .back),
         (⟨h3,g4,none⟩, ⟨h7,h5,none⟩, .fork [
           (⟨g4,g3,none⟩, ⟨d4,f5,none⟩, .mate),
           (⟨g4,h4,none⟩, ⟨d4,f5,none⟩, .mate)]),
         (⟨h3,h4,none⟩, ⟨g5,f3,none⟩, .fork [
           (⟨h4,g3,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,h3,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,g4,none⟩, ⟨d8,h4,none⟩, .mate),
           (⟨h4,h5,none⟩, ⟨d8,h4,none⟩, .mate)])]),
       (⟨g3,g4,none⟩, ⟨d8,g5,none⟩, .fork [
         (⟨g4,h3,none⟩, ⟨g5,h5,none⟩, .mate)])])]⟩

private theorem ok25 : plan25.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan26 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,e3,none⟩, ⟨f6,g4,none⟩],
   [⟨e3,d3,none⟩, ⟨d7,d5,none⟩, ⟨d1,e1,none⟩, ⟨e5,e4,none⟩], 4, .fork [
     (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .fork [
       (⟨d3,e3,none⟩, ⟨f2,g4,none⟩, .back),
       (⟨d3,c4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨c4,b5,none⟩, ⟨a7,a6,none⟩, .fork [
           (⟨b5,a4,none⟩, ⟨b7,b5,none⟩, .mate)])])]),
     (⟨e3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .mate)])]⟩

private theorem ok26 : plan26.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan27 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨h1,g1,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,g3,none⟩, ⟨f6,e4,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨b1,a3,none⟩, ⟨e4,f2,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f2,e4,none⟩, .back)]),
     (⟨g3,g4,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f2,e4,none⟩, .back),
       (⟨g4,f5,none⟩, ⟨d8,f6,none⟩, .mate),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])]⟩

private theorem ok27 : plan27.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan28 : Plan :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨g1,f3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,g3,none⟩, ⟨f6,e4,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨a3,b1,none⟩, ⟨e4,f2,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f2,e4,none⟩, .back)]),
     (⟨g3,g4,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f2,e4,none⟩, .back),
       (⟨g4,f5,none⟩, ⟨d8,f6,none⟩, .mate),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])]⟩

private theorem ok28 : plan28.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan29 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,g3,none⟩, ⟨f6,e4,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨b1,a3,none⟩, ⟨e4,f2,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f2,e4,none⟩, .back)]),
     (⟨g3,g4,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f2,e4,none⟩, .back),
       (⟨g4,f5,none⟩, ⟨d8,f6,none⟩, .mate),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])]⟩

private theorem ok29 : plan29.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan30 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,e3,none⟩, ⟨f6,g4,none⟩],
   [⟨e3,d3,none⟩, ⟨d7,d5,none⟩, ⟨d1,e1,none⟩, ⟨e5,e4,none⟩], 5, .fork [
     (⟨e3,d3,none⟩, ⟨g4,f2,none⟩, .fork [
       (⟨d3,e3,none⟩, ⟨f2,g4,none⟩, .back),
       (⟨d3,c4,none⟩, ⟨c6,a5,none⟩, .fork [
         (⟨c4,b4,none⟩, ⟨d8,e7,none⟩, .fork [
           (⟨b4,a5,none⟩, ⟨e7,c5,none⟩, .mate),
           (⟨b4,c3,none⟩, ⟨e7,c5,none⟩, .mate),
           (⟨b4,b5,none⟩, ⟨a7,a6,none⟩, .fork [
             (⟨b5,a5,none⟩, ⟨e7,c5,none⟩, .mate)])]),
         (⟨c4,b5,none⟩, ⟨a7,a6,none⟩, .fork [
           (⟨b5,b4,none⟩, ⟨d8,e7,none⟩, .fork [
             (⟨b4,a5,none⟩, ⟨e7,c5,none⟩, .mate),
             (⟨b4,c3,none⟩, ⟨e7,c5,none⟩, .mate)])]),
         (⟨c4,d5,none⟩, ⟨c7,c6,none⟩, .fork [
           (⟨d5,e5,none⟩, ⟨d8,f6,none⟩, .mate)])])]),
     (⟨e3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .mate)])]⟩

private theorem ok30 : plan30.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan31 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,g3,none⟩, ⟨f6,e4,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨b1,a3,none⟩, ⟨e4,f2,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f2,e4,none⟩, .back)]),
     (⟨g3,g4,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f2,e4,none⟩, .back),
       (⟨g4,f5,none⟩, ⟨d8,f6,none⟩, .mate),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])]⟩

private theorem ok31 : plan31.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan32 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,g3,none⟩, ⟨f6,e4,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨d1,c2,none⟩, ⟨e4,f2,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f2,e4,none⟩, .back)]),
     (⟨g3,g4,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f2,e4,none⟩, .back),
       (⟨g4,f5,none⟩, ⟨d8,f6,none⟩, .mate),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])]⟩

private theorem ok32 : plan32.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan33 : Plan :=
  ⟨⟨f2,f4,none⟩, [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨g8,f6,none⟩, ⟨f2,g3,none⟩, ⟨f6,e4,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨b1,a3,none⟩, ⟨e4,f2,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f2,e4,none⟩, .back)]),
     (⟨g3,g4,none⟩, ⟨e4,f2,none⟩, .fork [
       (⟨g4,g3,none⟩, ⟨f2,e4,none⟩, .back),
       (⟨g4,f5,none⟩, ⟨d8,f6,none⟩, .mate),
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨b4,f8,none⟩, .mate)])])]⟩

private theorem ok33 : plan33.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan34 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e2,f3,none⟩, ⟨d8,h4,none⟩, ⟨h2,h3,none⟩, ⟨h4,f4,none⟩],
   [⟨f3,e2,none⟩, ⟨f4,g3,none⟩, ⟨b1,a3,none⟩, ⟨c6,d4,none⟩], 5, .fork [
     (⟨f3,e2,none⟩, ⟨f4,e4,none⟩, .fork [
       (⟨e2,f2,none⟩, ⟨e4,d4,none⟩, .fork [
         (⟨f2,e1,none⟩, ⟨d4,h4,none⟩, .fork [
           (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .fork [
             (⟨e1,e2,none⟩, ⟨c6,d4,none⟩, .mate)]),
           (⟨e1,e2,none⟩, ⟨h4,e4,none⟩, .back)]),
         (⟨f2,e2,none⟩, ⟨d4,e4,none⟩, .back),
         (⟨f2,f3,none⟩, ⟨d4,f4,none⟩, .fork [
           (⟨f3,e2,none⟩, ⟨f4,e4,none⟩, .back)]),
         (⟨f2,g3,none⟩, ⟨d4,f4,none⟩, .mate)])])]⟩

private theorem ok34 : plan34.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan35 : Plan :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨g2,g4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,g2,none⟩, ⟨h4,g4,none⟩],
   [⟨g2,f2,none⟩, ⟨g4,h3,none⟩, ⟨f2,e1,none⟩, ⟨h3,h4,none⟩], 4, .fork [
     (⟨g2,f2,none⟩, ⟨g4,h4,none⟩, .fork [
       (⟨f2,g2,none⟩, ⟨h4,g4,none⟩, .back),
       (⟨f2,e3,none⟩, ⟨h4,d4,none⟩, .fork [
         (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .fork [
           (⟨f3,g2,none⟩, ⟨f4,g4,none⟩, .back)])]),
       (⟨f2,f3,none⟩, ⟨h4,f4,none⟩, .fork [
         (⟨f3,g2,none⟩, ⟨f4,g4,none⟩, .back)])])]⟩

private theorem ok35 : plan35.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan36 : Plan :=
  ⟨⟨e2,e3,none⟩, [⟨f1,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨e5,e4,none⟩, ⟨d2,d3,none⟩, ⟨h4,g4,none⟩],
   [⟨f2,f3,none⟩, ⟨g4,g2,none⟩], 3, .fork [
     (⟨g1,f3,none⟩, ⟨e4,f3,none⟩, .fork [
       (⟨e2,f1,none⟩, ⟨g4,g2,none⟩, .mate)]),
     (⟨f2,f3,none⟩, ⟨g4,g2,none⟩, .mate),
     (⟨e2,f1,none⟩, ⟨g4,d1,none⟩, .fork [
       (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
         (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])])]⟩

private theorem ok36 : plan36.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan37 : Plan :=
  ⟨⟨e2,e3,none⟩, [⟨f1,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨e5,e4,none⟩, ⟨d2,d4,none⟩, ⟨h4,g4,none⟩],
   [⟨f2,f3,none⟩, ⟨g4,g2,none⟩], 4, .fork [
     (⟨g1,f3,none⟩, ⟨g4,f3,none⟩, .fork [
       (⟨e2,f1,none⟩, ⟨f3,d1,none⟩, .fork [
         (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
           (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])])]),
     (⟨f2,f3,none⟩, ⟨g4,g2,none⟩, .mate),
     (⟨e2,f1,none⟩, ⟨g4,d1,none⟩, .fork [
       (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
         (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])])]⟩

private theorem ok37 : plan37.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan38 : Plan :=
  ⟨⟨a2,a3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨c6,d4,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨d1,g4,none⟩, ⟨g5,c1,none⟩],
   [⟨g4,d1,none⟩, ⟨c1,b2,none⟩, ⟨d1,c1,none⟩, ⟨b2,c1,none⟩], 4, .fork [
     (⟨g4,d1,none⟩, ⟨d4,c2,none⟩, .fork [
       (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .fork [
         (⟨e2,e1,none⟩, ⟨d4,c2,none⟩, .fork [
           (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .back)])])])]⟩

private theorem ok38 : plan38.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan39 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f1,g2,none⟩, ⟨c6,d4,none⟩],
   [⟨f3,g3,none⟩, ⟨d4,e2,none⟩, ⟨g3,h3,none⟩, ⟨g5,h6,none⟩], 3, .fork [
     (⟨f3,g3,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨g3,h3,none⟩, ⟨f4,h6,none⟩, .fork [
         (⟨h3,g3,none⟩, ⟨h6,f4,none⟩, .back)]),
       (⟨g3,h4,none⟩, ⟨f4,h6,none⟩, .fork [
         (⟨h4,g3,none⟩, ⟨h6,f4,none⟩, .back)])])]⟩

private theorem ok39 : plan39.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan40 : Plan :=
  ⟨⟨d2,d3,none⟩, [⟨d1,d2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨b4,d2,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩],
   [⟨f2,g2,none⟩, ⟨d2,f4,none⟩, ⟨h2,h3,none⟩, ⟨h4,g3,none⟩], 5, .fork [
     (⟨f2,g2,none⟩, ⟨h4,g4,none⟩, .fork [
       (⟨g2,f2,none⟩, ⟨g4,h4,none⟩, .fork [
         (⟨f2,g2,none⟩, ⟨h4,g4,none⟩, .back),
         (⟨f2,f3,none⟩, ⟨h4,h5,none⟩, .fork [
           (⟨f3,f2,none⟩, ⟨h5,h4,none⟩, .back),
           (⟨f3,g2,none⟩, ⟨h5,g4,none⟩, .back),
           (⟨f3,g3,none⟩, ⟨d2,e1,none⟩, .fork [
             (⟨g3,g2,none⟩, ⟨h5,g4,none⟩, .mate)]),
           (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)])])]),
     (⟨f2,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,g2,none⟩, ⟨h4,g4,none⟩, .fork [
         (⟨g2,f2,none⟩, ⟨g4,h4,none⟩, .fork [
           (⟨f2,g2,none⟩, ⟨h4,g4,none⟩, .back)])]),
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e5,none⟩, ⟨d4,c6,none⟩, .fork [
           (⟨e5,f5,none⟩, ⟨h4,g4,none⟩, .mate)])])])]⟩

private theorem ok40 : plan40.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan41 : Plan :=
  ⟨⟨f2,f3,none⟩, [⟨h2,h4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨b4,c5,none⟩, ⟨f2,g3,none⟩, ⟨g8,f6,none⟩, ⟨h1,h2,none⟩, ⟨f6,h5,none⟩],
   [⟨g3,h3,none⟩, ⟨d8,g5,none⟩, ⟨d1,e1,none⟩, ⟨h5,f4,none⟩], 3, .fork [
     (⟨g3,h3,none⟩, ⟨h5,f4,none⟩, .fork [
       (⟨h3,g3,none⟩, ⟨f4,h5,none⟩, .back),
       (⟨h3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨g4,g3,none⟩, ⟨f4,h5,none⟩, .mate)])]),
     (⟨g3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .fork [
         (⟨h5,h6,none⟩, ⟨c5,f8,none⟩, .mate)])])]⟩

private theorem ok41 : plan41.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan42 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨f1,b5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩, ⟨e2,f1,none⟩, ⟨g4,d1,none⟩],
   [⟨f1,g2,none⟩, ⟨d1,h5,none⟩, ⟨b5,f1,none⟩, ⟨h5,g4,none⟩], 2, .fork [
     (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
       (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])]⟩

private theorem ok42 : plan42.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan43 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨f1,g2,none⟩, ⟨f8,b4,none⟩, ⟨g2,d5,none⟩, ⟨d8,h4,none⟩, ⟨e1,f1,none⟩, ⟨h4,g4,none⟩, ⟨e2,e3,none⟩, ⟨g4,d1,none⟩],
   [⟨f1,g2,none⟩, ⟨g8,f6,none⟩, ⟨g2,g3,none⟩, ⟨d1,g4,none⟩], 2, .fork [
     (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
       (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])]⟩

private theorem ok43 : plan43.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan44 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨f1,g2,none⟩, ⟨f8,b4,none⟩, ⟨g2,d5,none⟩, ⟨d8,h4,none⟩, ⟨e1,f1,none⟩, ⟨h4,g4,none⟩, ⟨e2,e4,none⟩, ⟨g4,d1,none⟩],
   [⟨f1,g2,none⟩, ⟨g8,f6,none⟩, ⟨g2,g3,none⟩, ⟨d1,g4,none⟩], 2, .fork [
     (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
       (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])]⟩

private theorem ok44 : plan44.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan45 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩, ⟨f4,f5,none⟩, ⟨h4,e4,none⟩],
   [⟨e2,f2,none⟩, ⟨e4,f5,none⟩, ⟨f2,g3,none⟩, ⟨f5,f4,none⟩], 4, .fork [
     (⟨e2,f2,none⟩, ⟨e4,d4,none⟩, .fork [
       (⟨f2,e1,none⟩, ⟨d4,h4,none⟩, .fork [
         (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .fork [
           (⟨e1,e2,none⟩, ⟨c6,d4,none⟩, .mate)]),
         (⟨e1,e2,none⟩, ⟨h4,e4,none⟩, .back)]),
       (⟨f2,e2,none⟩, ⟨d4,e4,none⟩, .back),
       (⟨f2,f3,none⟩, ⟨d4,f4,none⟩, .fork [
         (⟨f3,e2,none⟩, ⟨f4,e4,none⟩, .back)]),
       (⟨f2,g3,none⟩, ⟨d4,f4,none⟩, .mate)])]⟩

private theorem ok45 : plan45.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan46 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨d7,d6,none⟩, ⟨f2,g2,none⟩, ⟨d8,g5,none⟩],
   [⟨g2,f2,none⟩, ⟨g5,f4,none⟩, ⟨f2,e1,none⟩, ⟨f4,h4,none⟩], 2, .fork [
     (⟨g2,f2,none⟩, ⟨g5,h4,none⟩, .fork [
       (⟨f2,g2,none⟩, ⟨h4,g5,none⟩, .back),
       (⟨f2,e3,none⟩, ⟨h4,d4,none⟩, .mate)])]⟩

private theorem ok46 : plan46.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan47 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨d7,d6,none⟩, ⟨f2,e3,none⟩, ⟨d8,g5,none⟩],
   [⟨f3,f4,none⟩, ⟨g5,g1,none⟩, ⟨e3,d3,none⟩, ⟨g1,d4,none⟩], 5, .fork [
     (⟨f3,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]),
     (⟨e3,f2,none⟩, ⟨g5,h4,none⟩, .fork [
       (⟨f2,g2,none⟩, ⟨h4,g5,none⟩, .fork [
         (⟨g2,f2,none⟩, ⟨g5,h4,none⟩, .back)]),
       (⟨f2,e3,none⟩, ⟨h4,d4,none⟩, .mate)]),
     (⟨e3,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨c6,e5,none⟩, .fork [
         (⟨d3,d4,none⟩, ⟨c7,c5,none⟩, .fork [
           (⟨d4,d5,none⟩, ⟨c8,e6,none⟩, .fork [
             (⟨d5,d6,none⟩, ⟨e8,c8,none⟩, .mate)])])]),
       (⟨d3,e4,none⟩, ⟨g5,e5,none⟩, .fork [
         (⟨e4,d3,none⟩, ⟨e5,d4,none⟩, .mate)]),
       (⟨d3,c4,none⟩, ⟨c8,e6,none⟩, .mate)]),
     (⟨e3,e4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e4,d3,none⟩, ⟨f4,d4,none⟩, .mate),
       (⟨e4,d5,none⟩, ⟨f4,d4,none⟩, .mate)])]⟩

private theorem ok47 : plan47.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan48 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨d7,d6,none⟩, ⟨f2,g3,none⟩, ⟨d8,g5,none⟩],
   [⟨g3,f2,none⟩, ⟨g5,f4,none⟩, ⟨f2,e1,none⟩, ⟨f4,h4,none⟩], 3, .fork [
     (⟨g3,f2,none⟩, ⟨g5,h4,none⟩, .fork [
       (⟨f2,g2,none⟩, ⟨h4,g5,none⟩, .fork [
         (⟨g2,f2,none⟩, ⟨g5,h4,none⟩, .back)]),
       (⟨f2,e3,none⟩, ⟨h4,d4,none⟩, .mate)])]⟩

private theorem ok48 : plan48.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan49 : Plan :=
  ⟨⟨a2,a3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨c6,d4,none⟩, ⟨c1,g5,none⟩, ⟨d8,g5,none⟩, ⟨d1,h5,none⟩, ⟨g5,c1,none⟩],
   [⟨h5,d1,none⟩, ⟨c1,b2,none⟩, ⟨d1,c1,none⟩, ⟨b2,c1,none⟩], 4, .fork [
     (⟨h5,d1,none⟩, ⟨d4,c2,none⟩, .fork [
       (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .fork [
         (⟨e2,e1,none⟩, ⟨d4,c2,none⟩, .fork [
           (⟨e1,e2,none⟩, ⟨c2,d4,none⟩, .back)])])])]⟩

private theorem ok49 : plan49.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan50 : Plan :=
  ⟨⟨e2,e4,none⟩, [⟨f1,a6,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩, ⟨e2,f1,none⟩, ⟨g4,d1,none⟩],
   [⟨f1,g2,none⟩, ⟨d1,h5,none⟩, ⟨a6,f1,none⟩, ⟨h5,g4,none⟩], 2, .fork [
     (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
       (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])]⟩

private theorem ok50 : plan50.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan51 : Plan :=
  ⟨⟨e2,e3,none⟩, [⟨f1,a6,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨e5,e4,none⟩, ⟨d2,d3,none⟩, ⟨h4,g4,none⟩],
   [⟨f2,f3,none⟩, ⟨g4,g2,none⟩], 3, .fork [
     (⟨g1,f3,none⟩, ⟨e4,f3,none⟩, .fork [
       (⟨e2,f1,none⟩, ⟨g4,g2,none⟩, .mate)]),
     (⟨f2,f3,none⟩, ⟨g4,g2,none⟩, .mate),
     (⟨e2,f1,none⟩, ⟨g4,d1,none⟩, .fork [
       (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
         (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])])]⟩

private theorem ok51 : plan51.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan52 : Plan :=
  ⟨⟨e2,e3,none⟩, [⟨f1,a6,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨e5,e4,none⟩, ⟨d2,d4,none⟩, ⟨h4,g4,none⟩],
   [⟨f2,f3,none⟩, ⟨g4,g2,none⟩], 4, .fork [
     (⟨g1,f3,none⟩, ⟨g4,f3,none⟩, .fork [
       (⟨e2,f1,none⟩, ⟨f3,d1,none⟩, .fork [
         (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
           (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])])]),
     (⟨f2,f3,none⟩, ⟨g4,g2,none⟩, .mate),
     (⟨e2,f1,none⟩, ⟨g4,d1,none⟩, .fork [
       (⟨f1,g2,none⟩, ⟨d1,g4,none⟩, .fork [
         (⟨g2,f1,none⟩, ⟨g4,d1,none⟩, .back)])])]⟩

private theorem ok52 : plan52.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plan53 : Plan :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨d7,d6,none⟩, ⟨g5,g6,none⟩, ⟨d8,h4,none⟩],
   [⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 2, .fork [
     (⟨f2,g2,none⟩, ⟨h4,g5,none⟩, .fork [
       (⟨g2,f2,none⟩, ⟨g5,h4,none⟩, .back)]),
     (⟨f2,e3,none⟩, ⟨h4,d4,none⟩, .mate)]⟩

private theorem ok53 : plan53.check = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

def plans := [plan0, plan1, plan2, plan3, plan4, plan5, plan6, plan7,
    plan8, plan9, plan10, plan11, plan12, plan13, plan14, plan15,
    plan16, plan17, plan18, plan19, plan20, plan21, plan22, plan23,
    plan24, plan25, plan26, plan27, plan28, plan29, plan30, plan31,
    plan32, plan33, plan34, plan35, plan36, plan37, plan38, plan39,
    plan40, plan41, plan42, plan43, plan44, plan45, plan46, plan47,
    plan48, plan49, plan50, plan51, plan52, plan53]

theorem passed : plans.all Plan.check = true := by
  simp only [plans, List.all_cons, List.all_nil,
    ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9,
    ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19,
    ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29,
    ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39,
    ok40, ok41, ok42, ok43, ok44, ok45, ok46, ok47, ok48, ok49,
    ok50, ok51, ok52, ok53, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Circuit
