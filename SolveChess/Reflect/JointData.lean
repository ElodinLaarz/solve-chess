import SolveChess.Reflect.FinishProof

/-! # Branches exported by checks/joint.py -/

namespace SolveChess.Reflect.Split.Develop.Finish.Joint

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def plan0 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan1 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan2 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan3 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan4 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan5 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan6 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan7 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan8 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan9 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan10 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan11 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group0 := [plan0, plan1, plan2, plan3, plan4, plan5, plan6, plan7, plan8, plan9, plan10, plan11]

private theorem group0_ok : group0.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan12 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan13 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨f8,b4,none⟩, ⟨e2,d3,none⟩, ⟨d7,d5,none⟩, ⟨g1,e2,none⟩, ⟨e5,e4,none⟩], 1,
   [⟨b8,c6,none⟩], .fork [
     (⟨d3,d4,none⟩, ⟨b8,c6,none⟩, .mate)]⟩

def plan14 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨f8,b4,none⟩, ⟨e2,d3,none⟩, ⟨d7,d5,none⟩, ⟨f1,e2,none⟩, ⟨e5,e4,none⟩], 1,
   [⟨b8,c6,none⟩], .fork [
     (⟨d3,d4,none⟩, ⟨b8,c6,none⟩, .mate)]⟩

def plan15 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨f8,b4,none⟩, ⟨e2,d3,none⟩, ⟨d7,d5,none⟩, ⟨d1,e2,none⟩, ⟨e5,e4,none⟩], 1,
   [⟨b8,c6,none⟩], .fork [
     (⟨d3,d4,none⟩, ⟨b8,c6,none⟩, .mate)]⟩

def plan16 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨g5,g6,none⟩, ⟨f7,g6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan17 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨b4,c3,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan18 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,g5,none⟩, ⟨h2,h3,none⟩, ⟨g5,g3,none⟩], 0,
   [], .mate⟩

def plan19 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,f3,none⟩, ⟨e5,e4,none⟩], 3,
   [⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g4,e4,none⟩, ⟨g5,g6,none⟩, ⟨g6,e4,none⟩], .fork [
     (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
         (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
       (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
         (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
         (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])])]⟩

def plan20 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨e2,e3,none⟩, ⟨f8,b4,none⟩, ⟨e3,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan21 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan22 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨a1,a2,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan23 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨e2,e3,none⟩, ⟨f8,b4,none⟩, ⟨e3,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def group1 := [plan12, plan13, plan14, plan15, plan16, plan17, plan18, plan19, plan20, plan21, plan22, plan23]

private theorem group1_ok : group1.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan24 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,b2,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan25 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan26 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨a2,a3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan27 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨b1,a3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan28 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨b2,b3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan29 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨f8,b4,none⟩, ⟨e2,f3,none⟩, ⟨d8,f6,none⟩, ⟨f3,e4,none⟩, ⟨d7,d5,none⟩], 2,
   [⟨c8,e6,none⟩, ⟨f6,f5,none⟩, ⟨f6,a6,none⟩, ⟨a6,c4,none⟩], .fork [
     (⟨e4,d5,none⟩, ⟨c8,e6,none⟩, .fork [
       (⟨d5,e4,none⟩, ⟨f6,f5,none⟩, .mate)]),
     (⟨e4,d3,none⟩, ⟨f6,a6,none⟩, .fork [
       (⟨c2,c4,none⟩, ⟨a6,c4,none⟩, .mate)])]⟩

def plan30 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨f1,d3,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨d8,f6,none⟩, ⟨e2,e3,none⟩, ⟨b4,c5,none⟩], 1,
   [⟨f6,f2,none⟩], .fork [
     (⟨e3,e2,none⟩, ⟨f6,f2,none⟩, .mate)]⟩

def plan31 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,e3,none⟩, ⟨f8,c5,none⟩, ⟨e3,f3,none⟩, ⟨d8,f6,none⟩], 3,
   [⟨d7,d6,none⟩, ⟨f6,h6,none⟩, ⟨f6,f4,none⟩, ⟨c5,f2,none⟩, ⟨f6,h4,none⟩, ⟨f6,f2,none⟩, ⟨f2,d4,none⟩, ⟨d4,e4,none⟩], .fork [
     (⟨f3,g4,none⟩, ⟨d7,d6,none⟩, .fork [
       (⟨g4,h5,none⟩, ⟨f6,h6,none⟩, .mate),
       (⟨g4,g3,none⟩, ⟨f6,f4,none⟩, .mate)]),
     (⟨f3,g3,none⟩, ⟨c5,f2,none⟩, .fork [
       (⟨g3,g4,none⟩, ⟨d7,d6,none⟩, .fork [
         (⟨g4,h5,none⟩, ⟨f6,h6,none⟩, .mate)]),
       (⟨g3,h3,none⟩, ⟨f6,h4,none⟩, .mate)]),
     (⟨f3,e2,none⟩, ⟨f6,f2,none⟩, .fork [
       (⟨e2,d3,none⟩, ⟨f2,d4,none⟩, .fork [
         (⟨d3,e2,none⟩, ⟨d4,e4,none⟩, .mate)])])]⟩

def plan32 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨d1,e1,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan33 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨g1,e2,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨g5,f4,none⟩, ⟨f4,e4,none⟩], .fork [
     (⟨e2,d4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨f3,e2,none⟩, ⟨f4,e4,none⟩, .mate)])]⟩

def plan34 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨f1,e2,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan35 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨d1,e2,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def group2 := [plan24, plan25, plan26, plan27, plan28, plan29, plan30, plan31, plan32, plan33, plan34, plan35]

private theorem group2_ok : group2.all Case.check = true := by
  iterate 7
    apply one
    · as_aux_lemma => decide +kernel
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
    · as_aux_lemma => decide +kernel
    rfl
  iterate 4
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan36 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨a2,a3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan37 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨b1,a3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan38 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨b2,b3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan39 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨e2,f3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,e4,none⟩], .fork [
     (⟨f3,e2,none⟩, ⟨f4,e4,none⟩, .mate)]⟩

def plan40 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨c2,c3,none⟩, ⟨g5,f4,none⟩], 1,
   [⟨f4,e4,none⟩], .fork [
     (⟨f3,e2,none⟩, ⟨f4,e4,none⟩, .mate)]⟩

def plan41 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨b1,c3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan42 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨g1,f3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan43 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨d2,d3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan44 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨f1,d3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan45 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan46 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨e3,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan47 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h1,g1,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def group3 := [plan36, plan37, plan38, plan39, plan40, plan41, plan42, plan43, plan44, plan45, plan46, plan47]

private theorem group3_ok : group3.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan48 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨h1,h2,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan49 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨e2,e3,none⟩, ⟨f8,b4,none⟩, ⟨e3,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan50 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan51 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨g1,h3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan52 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan53 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan54 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨h2,h3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan55 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨g1,h3,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan56 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨h2,h3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan57 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨g1,h3,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan58 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan59 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨a1,a2,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def group4 := [plan48, plan49, plan50, plan51, plan52, plan53, plan54, plan55, plan56, plan57, plan58, plan59]

private theorem group4_ok : group4.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan60 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨b1,a3,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan61 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan62 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨a2,a4,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan63 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨a2,a4,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan64 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan65 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan66 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨b2,b4,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan67 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨b2,b4,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan68 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨c3,c4,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan69 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan70 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan71 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨c2,c4,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def group5 := [plan60, plan61, plan62, plan63, plan64, plan65, plan66, plan67, plan68, plan69, plan70, plan71]

private theorem group5_ok : group5.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan72 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨f1,c4,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan73 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan74 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan75 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan76 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,e4,none⟩, ⟨d7,d5,none⟩], 3,
   [⟨c8,e6,none⟩, ⟨g8,f6,none⟩, ⟨e5,e4,none⟩], .fork [
     (⟨e4,d5,none⟩, ⟨c8,e6,none⟩, .fork [
       (⟨d5,e4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
         (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .mate)])]),
     (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
     (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .mate)]⟩

def plan77 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan78 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨g5,g6,none⟩, ⟨f7,g6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan79 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨h2,h3,none⟩, ⟨b4,c3,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan80 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨f8,b4,none⟩, ⟨e2,f3,none⟩, ⟨d8,f6,none⟩, ⟨f3,g4,none⟩, ⟨d7,d6,none⟩], 2,
   [⟨f6,h6,none⟩, ⟨f6,g5,none⟩, ⟨g5,g4,none⟩], .fork [
     (⟨g4,h5,none⟩, ⟨f6,h6,none⟩, .mate),
     (⟨g4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
       (⟨g3,f3,none⟩, ⟨g5,g4,none⟩, .mate),
       (⟨d1,g4,none⟩, ⟨g5,g4,none⟩, .mate)])]⟩

def plan81 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨b4,c3,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan82 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,g5,none⟩, ⟨g2,g4,none⟩, ⟨g5,h4,none⟩], 0,
   [], .mate⟩

def plan83 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g1,h3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨b4,c5,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨c5,f2,none⟩], .fork [
     (⟨h3,f2,none⟩, ⟨c5,f2,none⟩, .mate)]⟩

def group6 := [plan72, plan73, plan74, plan75, plan76, plan77, plan78, plan79, plan80, plan81, plan82, plan83]

private theorem group6_ok : group6.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan84 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨b4,c3,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan85 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g1,h3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨b4,c5,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨c5,f2,none⟩], .fork [
     (⟨h3,f2,none⟩, ⟨c5,f2,none⟩, .mate)]⟩

def plan86 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,g5,none⟩, ⟨h2,h4,none⟩, ⟨g5,g3,none⟩], 0,
   [], .mate⟩

def plan87 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h1,h3,none⟩, ⟨f8,b4,none⟩, ⟨h3,a3,none⟩, ⟨a7,a5,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan88 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g3,none⟩, ⟨d8,g5,none⟩, ⟨h2,h4,none⟩, ⟨g5,g3,none⟩], 0,
   [], .mate⟩

def plan89 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨h2,h4,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan90 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨a4,a5,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan91 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨b4,b5,none⟩, ⟨f8,b4,none⟩, ⟨e2,e4,none⟩, ⟨d8,h4,none⟩, ⟨e1,e2,none⟩, ⟨h4,e4,none⟩], 0,
   [], .mate⟩

def plan92 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨f1,b5,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan93 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨b4,b5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,g5,none⟩, ⟨f2,f3,none⟩, ⟨g5,h4,none⟩], 0,
   [], .mate⟩

def plan94 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨b4,b5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,g5,none⟩, ⟨f2,f4,none⟩, ⟨g5,h4,none⟩], 0,
   [], .mate⟩

def plan95 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,e5,none⟩, ⟨b4,f8,none⟩, ⟨g3,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group7 := [plan84, plan85, plan86, plan87, plan88, plan89, plan90, plan91, plan92, plan93, plan94, plan95]

private theorem group7_ok : group7.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan96 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f3,e5,none⟩, ⟨d8,g5,none⟩, ⟨f2,f3,none⟩, ⟨g5,h4,none⟩], 0,
   [], .mate⟩

def plan97 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f3,e5,none⟩, ⟨d8,g5,none⟩, ⟨f2,f4,none⟩, ⟨g5,h4,none⟩], 0,
   [], .mate⟩

def plan98 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨h4,d8,none⟩, ⟨g3,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan99 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨d8,g5,none⟩, ⟨f1,a6,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan100 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨e5,f4,none⟩, ⟨g5,g6,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group8 := [plan96, plan97, plan98, plan99, plan100]

private theorem group8_ok : group8.all Case.check = true := by
  iterate 5
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plans := [group0, group1, group2, group3, group4, group5, group6, group7, group8].flatten

theorem passed : plans.all Case.check = true := by
  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,
    group0_ok, group1_ok, group2_ok, group3_ok, group4_ok, group5_ok, group6_ok, group7_ok, group8_ok, List.all_nil, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Finish.Joint
