import SolveChess.Reflect.FinishProof

/-! # Branches exported by checks/close.py -/

namespace SolveChess.Reflect.Split.Develop.Finish.Guard

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def plan0 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan1 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan2 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan3 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan4 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan5 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan6 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan7 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan8 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan9 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan10 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan11 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group0 := [plan0, plan1, plan2, plan3, plan4, plan5, plan6, plan7, plan8, plan9, plan10, plan11]

private theorem group0_ok : group0.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan12 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan13 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan14 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan15 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan16 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan17 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan18 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan19 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan20 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan21 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan22 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan23 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group1 := [plan12, plan13, plan14, plan15, plan16, plan17, plan18, plan19, plan20, plan21, plan22, plan23]

private theorem group1_ok : group1.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan24 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan25 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan26 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan27 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan28 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan29 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan30 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan31 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan32 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan33 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan34 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan35 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group2 := [plan24, plan25, plan26, plan27, plan28, plan29, plan30, plan31, plan32, plan33, plan34, plan35]

private theorem group2_ok : group2.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan36 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan37 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan38 : Case :=
  ⟨⟨c2,c3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan39 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan40 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan41 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan42 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan43 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan44 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan45 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan46 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h3,f4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan47 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h3,f4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group3 := [plan36, plan37, plan38, plan39, plan40, plan41, plan42, plan43, plan44, plan45, plan46, plan47]

private theorem group3_ok : group3.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan48 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h3,g1,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan49 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h3,g1,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan50 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h3,g1,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan51 : Case :=
  ⟨⟨g1,h3,none⟩, [⟨h3,g1,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan52 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,e5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan53 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,e5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan54 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,e5,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan55 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,e5,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan56 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan57 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan58 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan59 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group4 := [plan48, plan49, plan50, plan51, plan52, plan53, plan54, plan55, plan56, plan57, plan58, plan59]

private theorem group4_ok : group4.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan60 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan61 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan62 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan63 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,d4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan64 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f3,h2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan65 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f3,h2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan66 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨h2,h4,none⟩, ⟨b8,c6,none⟩, ⟨f3,h2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan67 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨h2,h4,none⟩, ⟨b8,c6,none⟩, ⟨f3,h2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan68 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan69 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan70 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan71 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group5 := [plan60, plan61, plan62, plan63, plan64, plan65, plan66, plan67, plan68, plan69, plan70, plan71]

private theorem group5_ok : group5.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan72 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,b5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan73 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,b5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan74 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,b5,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan75 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,b5,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan76 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan77 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan78 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan79 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,a4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan80 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan81 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan82 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan83 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group6 := [plan72, plan73, plan74, plan75, plan76, plan77, plan78, plan79, plan80, plan81, plan82, plan83]

private theorem group6_ok : group6.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan84 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan85 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan86 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨b2,b3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan87 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan88 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨f3,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan89 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan90 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan91 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan92 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan93 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,e5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan94 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,f5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan95 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group7 := [plan84, plan85, plan86, plan87, plan88, plan89, plan90, plan91, plan92, plan93, plan94, plan95]

private theorem group7_ok : group7.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan96 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan97 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g2,g3,none⟩, ⟨b8,c6,none⟩, ⟨g3,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan98 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g2,g3,none⟩, ⟨b8,c6,none⟩, ⟨g3,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan99 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan100 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan101 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan102 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan103 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan104 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan105 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan106 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan107 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group8 := [plan96, plan97, plan98, plan99, plan100, plan101, plan102, plan103, plan104, plan105, plan106, plan107]

private theorem group8_ok : group8.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan108 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a3,c4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan109 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a3,c4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan110 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a3,c4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan111 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a3,c4,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan112 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan113 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan114 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan115 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨a1,b1,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan116 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨b2,b3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan117 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan118 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan119 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group9 := [plan108, plan109, plan110, plan111, plan112, plan113, plan114, plan115, plan116, plan117, plan118, plan119]

private theorem group9_ok : group9.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan120 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨f3,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan121 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan122 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan123 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan124 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan125 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,e5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan126 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,f5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan127 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan128 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan129 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨g2,g3,none⟩, ⟨b8,c6,none⟩, ⟨g3,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan130 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨g2,g3,none⟩, ⟨b8,c6,none⟩, ⟨g3,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan131 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group10 := [plan120, plan121, plan122, plan123, plan124, plan125, plan126, plan127, plan128, plan129, plan130, plan131]

private theorem group10_ok : group10.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan132 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan133 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan134 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan135 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan136 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan137 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan138 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan139 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan140 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan141 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨h1,h2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h1,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan142 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨h1,h2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h1,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan143 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨g2,g3,none⟩, ⟨b8,c6,none⟩, ⟨g3,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group11 := [plan132, plan133, plan134, plan135, plan136, plan137, plan138, plan139, plan140, plan141, plan142, plan143]

private theorem group11_ok : group11.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan144 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨g2,g3,none⟩, ⟨b8,c6,none⟩, ⟨g3,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan145 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨e1,f2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,e1,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan146 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan147 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan148 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨b2,b3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan149 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan150 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan151 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,e5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan152 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨f3,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,f5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan153 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨b1,d2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan154 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨c1,d2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan155 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨c1,b2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group12 := [plan144, plan145, plan146, plan147, plan148, plan149, plan150, plan151, plan152, plan153, plan154, plan155]

private theorem group12_ok : group12.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan156 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨c1,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan157 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan158 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan159 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan160 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan161 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan162 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨d2,d4,none⟩, ⟨f8,b4,none⟩, ⟨b1,d2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan163 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨d2,d4,none⟩, ⟨f8,b4,none⟩, ⟨c1,d2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan164 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨b1,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan165 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan166 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan167 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group13 := [plan156, plan157, plan158, plan159, plan160, plan161, plan162, plan163, plan164, plan165, plan166, plan167]

private theorem group13_ok : group13.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan168 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨c4,c5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan169 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c1,b2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan170 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c1,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan171 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan172 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan173 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan174 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan175 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan176 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f3,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan177 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨b1,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan178 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨a1,a2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan179 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨a1,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group14 := [plan168, plan169, plan170, plan171, plan172, plan173, plan174, plan175, plan176, plan177, plan178, plan179]

private theorem group14_ok : group14.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan180 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan181 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan182 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨a4,a5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan183 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan184 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨c1,d2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan185 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨b1,d2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan186 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨d2,d3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan187 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨c3,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan188 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan189 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,a3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan190 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,b2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan191 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨b3,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group15 := [plan180, plan181, plan182, plan183, plan184, plan185, plan186, plan187, plan188, plan189, plan190, plan191]

private theorem group15_ok : group15.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan192 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan193 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan194 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan195 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan196 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan197 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,e5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan198 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨f4,f5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan199 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨a3,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan200 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan201 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan202 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan203 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group16 := [plan192, plan193, plan194, plan195, plan196, plan197, plan198, plan199, plan200, plan201, plan202, plan203]

private theorem group16_ok : group16.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan204 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨f2,e1,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan205 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan206 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan207 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan208 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan209 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan210 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨e5,e6,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan211 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan212 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan213 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan214 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan215 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group17 := [plan204, plan205, plan206, plan207, plan208, plan209, plan210, plan211, plan212, plan213, plan214, plan215]

private theorem group17_ok : group17.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan216 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨d2,d4,none⟩, ⟨f8,b4,none⟩, ⟨b1,d2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan217 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨d2,d4,none⟩, ⟨f8,b4,none⟩, ⟨c1,d2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan218 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨b1,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan219 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan220 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan221 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨c4,c5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan222 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c1,b2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan223 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c1,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan224 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan225 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan226 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f4,e5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan227 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f4,f5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group18 := [plan216, plan217, plan218, plan219, plan220, plan221, plan222, plan223, plan224, plan225, plan226, plan227]

private theorem group18_ok : group18.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan228 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨b1,a3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan229 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨a1,a2,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan230 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan231 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨a4,a5,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan232 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨b4,b5,none⟩, ⟨c6,b8,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan233 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨b4,b5,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan234 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan235 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan236 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan237 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan238 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan239 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group19 := [plan228, plan229, plan230, plan231, plan232, plan233, plan234, plan235, plan236, plan237, plan238, plan239]

private theorem group19_ok : group19.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan240 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan241 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨g3,g4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan242 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨g3,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan243 : Case :=
  ⟨⟨g2,g3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨g3,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan244 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨e1,f2,none⟩, ⟨b8,c6,none⟩, ⟨f2,e1,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan245 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨c1,d2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan246 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨b1,d2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan247 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan248 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan249 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,b2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan250 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan251 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group20 := [plan240, plan241, plan242, plan243, plan244, plan245, plan246, plan247, plan248, plan249, plan250, plan251]

private theorem group20_ok : group20.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan252 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan253 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨h2,h4,none⟩, ⟨b8,c6,none⟩, ⟨h4,h5,none⟩, ⟨f8,b4,none⟩, ⟨h1,h4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan254 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨c1,d2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan255 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨b1,d2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan256 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨b1,c3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan257 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan258 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan259 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨c1,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan260 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨c1,b2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan261 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨b4,b5,none⟩, ⟨c6,b8,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan262 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan263 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨b1,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group21 := [plan252, plan253, plan254, plan255, plan256, plan257, plan258, plan259, plan260, plan261, plan262, plan263]

private theorem group21_ok : group21.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan264 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨a1,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan265 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨a1,a2,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan266 : Case :=
  ⟨⟨f2,f3,none⟩, [⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨a4,a5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan267 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e2,f3,none⟩, ⟨f8,b4,none⟩, ⟨g1,e2,none⟩, ⟨e5,e4,none⟩], 5,
   [⟨d7,d5,none⟩, ⟨g7,g6,none⟩, ⟨b4,d6,none⟩, ⟨d8,g5,none⟩, ⟨d8,f6,none⟩, ⟨d7,d6,none⟩, ⟨f6,h6,none⟩, ⟨f6,g5,none⟩, ⟨f6,e6,none⟩, ⟨f6,g6,none⟩, ⟨g6,e4,none⟩, ⟨g5,g4,none⟩, ⟨c6,e5,none⟩, ⟨c7,c5,none⟩], .fork [
     (⟨f3,g4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .mate),
       (⟨g4,f4,none⟩, ⟨b4,d6,none⟩, .mate),
       (⟨g4,g3,none⟩, ⟨d8,g5,none⟩, .mate)]),
     (⟨f3,f4,none⟩, ⟨d8,f6,none⟩, .fork [
       (⟨f4,g4,none⟩, ⟨d7,d6,none⟩, .fork [
         (⟨g4,h5,none⟩, ⟨f6,h6,none⟩, .mate),
         (⟨g4,g3,none⟩, ⟨f6,g5,none⟩, .mate)]),
       (⟨f4,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,d5,none⟩, ⟨f6,e6,none⟩, .mate),
         (⟨e4,d3,none⟩, ⟨f6,g6,none⟩, .fork [
           (⟨e3,e4,none⟩, ⟨g6,e4,none⟩, .mate)])]),
       (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
         (⟨g3,h3,none⟩, ⟨d7,d6,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)])])]),
     (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,f4,none⟩, ⟨d8,f6,none⟩, .fork [
         (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨c6,e5,none⟩, .mate)])]),
       (⟨e4,f3,none⟩, ⟨c6,e5,none⟩, .fork [
         (⟨f3,f4,none⟩, ⟨d8,f6,none⟩, .fork [
           (⟨f4,g3,none⟩, ⟨f6,g5,none⟩, .mate)]),
         (⟨f3,g3,none⟩, ⟨d8,g5,none⟩, .mate)]),
       (⟨e4,d3,none⟩, ⟨c6,e5,none⟩, .fork [
         (⟨d3,d4,none⟩, ⟨c7,c5,none⟩, .fork [
           (⟨d4,e5,none⟩, ⟨d8,f6,none⟩, .fork [
             (⟨e5,d5,none⟩, ⟨f6,e6,none⟩, .mate)])])])]),
     (⟨f3,g3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨g3,h3,none⟩, ⟨d7,d6,none⟩, .fork [
         (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)])])]⟩

def plan268 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨e3,e4,none⟩, ⟨f8,b4,none⟩, ⟨d2,d3,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan269 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨d1,e1,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan270 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨d1,d2,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan271 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨b1,d2,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨g5,f4,none⟩, .mate),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan272 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨c1,d2,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan273 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan274 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan275 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨b2,b3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def group22 := [plan264, plan265, plan266, plan267, plan268, plan269, plan270, plan271, plan272, plan273, plan274, plan275]

private theorem group22_ok : group22.all Case.check = true := by
  iterate 3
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
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    rfl
  iterate 8
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan276 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,g5,none⟩], 3,
   [⟨g8,f6,none⟩, ⟨g5,g4,none⟩, ⟨g4,f4,none⟩, ⟨e5,e4,none⟩, ⟨c6,e5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
         (⟨f3,e3,none⟩, ⟨g4,f4,none⟩, .mate)])]),
     (⟨e3,f3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨c6,e5,none⟩, .mate)]),
       (⟨d3,e4,none⟩, ⟨c6,e5,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan277 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan278 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨d3,d4,none⟩, ⟨d8,g5,none⟩], 4,
   [⟨g8,f6,none⟩, ⟨e5,e4,none⟩, ⟨g5,d5,none⟩, ⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g4,e4,none⟩, ⟨g5,g6,none⟩, ⟨g6,e4,none⟩, ⟨b7,b5,none⟩, ⟨d5,c4,none⟩, ⟨g5,f4,none⟩, ⟨f4,d4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
         (⟨d3,c4,none⟩, ⟨g5,d5,none⟩, .mate)])]),
     (⟨e3,f3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])])]),
     (⟨e3,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨d3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])]),
       (⟨d3,c4,none⟩, ⟨b7,b5,none⟩, .fork [
         (⟨c4,b3,none⟩, ⟨g5,d5,none⟩, .fork [
           (⟨c2,c4,none⟩, ⟨d5,c4,none⟩, .mate)])])]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)])]⟩

def plan279 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨e3,f3,none⟩, ⟨d8,f6,none⟩], 4,
   [⟨d7,d6,none⟩, ⟨g7,g6,none⟩, ⟨f6,g6,none⟩, ⟨g6,g4,none⟩, ⟨g4,f4,none⟩, ⟨g6,g5,none⟩, ⟨g5,f4,none⟩, ⟨d7,d5,none⟩, ⟨c8,e6,none⟩, ⟨f6,f5,none⟩, ⟨f5,f4,none⟩, ⟨f6,f4,none⟩, ⟨b4,e7,none⟩, ⟨g5,h4,none⟩, ⟨c6,d4,none⟩, ⟨g8,f6,none⟩, ⟨g5,g4,none⟩], .fork [
     (⟨f3,g4,none⟩, ⟨d7,d6,none⟩, .fork [
       (⟨g4,h5,none⟩, ⟨g7,g6,none⟩, .mate),
       (⟨g4,g3,none⟩, ⟨f6,g6,none⟩, .fork [
         (⟨g3,h4,none⟩, ⟨g6,g4,none⟩, .mate),
         (⟨g3,f3,none⟩, ⟨g6,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate)])])]),
     (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
       (⟨e4,d5,none⟩, ⟨c8,e6,none⟩, .fork [
         (⟨d5,e4,none⟩, ⟨f6,f5,none⟩, .fork [
           (⟨e4,e3,none⟩, ⟨f5,f4,none⟩, .mate)])]),
       (⟨e4,e3,none⟩, ⟨f6,f4,none⟩, .mate)]),
     (⟨f3,g3,none⟩, ⟨f6,g6,none⟩, .fork [
       (⟨g3,h4,none⟩, ⟨b4,e7,none⟩, .fork [
         (⟨h4,h3,none⟩, ⟨d7,d6,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)]),
         (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨h4,h3,none⟩, ⟨g5,h4,none⟩, .mate)])]),
       (⟨g3,h3,none⟩, ⟨d7,d6,none⟩, .fork [
         (⟨h3,h4,none⟩, ⟨g6,g4,none⟩, .mate),
         (⟨g2,g4,none⟩, ⟨g6,g4,none⟩, .mate)]),
       (⟨g3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
         (⟨f3,e3,none⟩, ⟨g6,g5,none⟩, .fork [
           (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .mate),
           (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]),
       (⟨c1,g5,none⟩, ⟨g6,g5,none⟩, .fork [
         (⟨g3,h3,none⟩, ⟨d7,d6,none⟩, .fork [
           (⟨g2,g4,none⟩, ⟨g5,g4,none⟩, .mate)]),
         (⟨g3,f3,none⟩, ⟨g5,f4,none⟩, .mate)])]),
     (⟨f3,e3,none⟩, ⟨f6,f4,none⟩, .mate),
     (⟨c1,f4,none⟩, ⟨f6,f4,none⟩, .mate)]⟩

def plan280 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨e3,e4,none⟩, ⟨d8,h4,none⟩], 3,
   [⟨g8,e7,none⟩, ⟨c6,d4,none⟩, ⟨h4,f4,none⟩, ⟨h4,g4,none⟩, ⟨g4,f4,none⟩, ⟨g8,f6,none⟩, ⟨h4,h5,none⟩], .fork [
     (⟨e4,f5,none⟩, ⟨g8,e7,none⟩, .mate),
     (⟨e4,d5,none⟩, ⟨g8,e7,none⟩, .mate),
     (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e3,none⟩, ⟨h4,f4,none⟩, .mate)]),
     (⟨e4,e3,none⟩, ⟨h4,f4,none⟩, .mate),
     (⟨c1,f4,none⟩, ⟨h4,f4,none⟩, .fork [
       (⟨e4,d5,none⟩, ⟨g8,e7,none⟩, .mate)]),
     (⟨g2,g4,none⟩, ⟨h4,g4,none⟩, .fork [
       (⟨e4,d5,none⟩, ⟨g8,e7,none⟩, .mate),
       (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate),
       (⟨c1,f4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate)]),
       (⟨f2,f4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,e3,none⟩, ⟨g4,f4,none⟩, .mate)])]),
     (⟨f2,f4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f5,none⟩, ⟨h4,h5,none⟩, .mate),
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .fork [
         (⟨f3,e3,none⟩, ⟨h4,f4,none⟩, .mate)]),
       (⟨e4,e3,none⟩, ⟨h4,f4,none⟩, .mate)])]⟩

def plan281 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,c3,none⟩, ⟨f8,b4,none⟩, ⟨c3,c4,none⟩, ⟨d7,d5,none⟩], 5,
   [⟨c6,d4,none⟩, ⟨c7,c5,none⟩, ⟨d8,a5,none⟩, ⟨a5,c7,none⟩, ⟨d4,b5,none⟩, ⟨g8,f6,none⟩, ⟨c8,d7,none⟩, ⟨a5,b4,none⟩, ⟨b7,b5,none⟩, ⟨d8,e7,none⟩], .fork [
     (⟨c4,b5,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨b5,b4,none⟩, ⟨c7,c5,none⟩, .fork [
         (⟨b4,c5,none⟩, ⟨d8,a5,none⟩, .fork [
           (⟨c5,d6,none⟩, ⟨a5,c7,none⟩, .fork [
             (⟨d6,c7,none⟩, ⟨d4,b5,none⟩, .mate),
             (⟨d6,d5,none⟩, ⟨g8,f6,none⟩, .mate)])]),
         (⟨b4,a4,none⟩, ⟨c8,d7,none⟩, .fork [
           (⟨a4,a3,none⟩, ⟨d8,a5,none⟩, .mate)]),
         (⟨b4,c3,none⟩, ⟨d8,a5,none⟩, .fork [
           (⟨b2,b4,none⟩, ⟨a5,b4,none⟩, .mate)]),
         (⟨b4,a3,none⟩, ⟨d8,a5,none⟩, .mate)]),
       (⟨b5,a4,none⟩, ⟨b7,b5,none⟩, .fork [
         (⟨a4,b4,none⟩, ⟨c7,c5,none⟩, .fork [
           (⟨b4,c5,none⟩, ⟨d8,e7,none⟩, .fork [
             (⟨c5,d5,none⟩, ⟨g8,f6,none⟩, .mate)]),
           (⟨b4,c3,none⟩, ⟨d8,a5,none⟩, .fork [
             (⟨b2,b4,none⟩, ⟨a5,b4,none⟩, .mate)]),
           (⟨b4,a3,none⟩, ⟨d8,a5,none⟩, .mate)])])]),
     (⟨c4,b3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨b3,b4,none⟩, ⟨c7,c5,none⟩, .fork [
         (⟨b4,c5,none⟩, ⟨d8,a5,none⟩, .fork [
           (⟨c5,d6,none⟩, ⟨a5,c7,none⟩, .fork [
             (⟨d6,c7,none⟩, ⟨d4,b5,none⟩, .mate),
             (⟨d6,d5,none⟩, ⟨g8,f6,none⟩, .mate)])]),
         (⟨b4,a4,none⟩, ⟨c8,d7,none⟩, .fork [
           (⟨a4,a3,none⟩, ⟨d8,a5,none⟩, .mate)]),
         (⟨b4,c3,none⟩, ⟨d8,a5,none⟩, .fork [
           (⟨b2,b4,none⟩, ⟨a5,b4,none⟩, .mate)]),
         (⟨b4,a3,none⟩, ⟨d8,a5,none⟩, .mate)]),
       (⟨b3,a4,none⟩, ⟨b7,b5,none⟩, .fork [
         (⟨a4,b4,none⟩, ⟨c7,c5,none⟩, .fork [
           (⟨b4,c5,none⟩, ⟨d8,e7,none⟩, .fork [
             (⟨c5,d5,none⟩, ⟨g8,f6,none⟩, .mate)]),
           (⟨b4,c3,none⟩, ⟨d8,a5,none⟩, .fork [
             (⟨b2,b4,none⟩, ⟨a5,b4,none⟩, .mate)]),
           (⟨b4,a3,none⟩, ⟨d8,a5,none⟩, .mate)])])])]⟩

def plan282 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .mate),
     (⟨e3,e2,none⟩, ⟨c6,d4,none⟩, .mate),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,e2,none⟩, ⟨c6,d4,none⟩, .mate)])]⟩

def plan283 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨d2,c2,none⟩, ⟨c6,d4,none⟩], 0,
   [], .mate⟩

def plan284 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 2,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate)]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan285 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨c1,g5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,g5,none⟩, ⟨d1,c1,none⟩, ⟨g5,c1,none⟩], 0,
   [], .mate⟩

def plan286 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨c1,f4,none⟩, ⟨b8,c6,none⟩, ⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨e5,f4,none⟩], 5,
   [⟨d8,f6,none⟩, ⟨d7,d5,none⟩, ⟨f6,h6,none⟩, ⟨f6,g5,none⟩, ⟨c6,e5,none⟩, ⟨f6,e5,none⟩, ⟨c6,d4,none⟩, ⟨b4,e7,none⟩, ⟨d7,d6,none⟩, ⟨g5,g4,none⟩, ⟨g8,f6,none⟩, ⟨c7,c5,none⟩, ⟨f6,d4,none⟩, ⟨d4,g4,none⟩, ⟨e5,g4,none⟩, ⟨g7,g6,none⟩, ⟨f6,e6,none⟩, ⟨d8,d6,none⟩], .fork [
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
             (⟨d5,d4,none⟩, ⟨c7,c5,none⟩, .mate)])])])])]⟩

def plan287 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨c1,d2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group23 := [plan276, plan277, plan278, plan279, plan280, plan281, plan282, plan283, plan284, plan285, plan286, plan287]

private theorem group23_ok : group23.all Case.check = true := by
  iterate 2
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
  iterate 4
    apply one
    · as_aux_lemma => decide +kernel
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
      · as_aux_lemma => decide +kernel
      rfl
    rfl
  iterate 1
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan288 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨b1,d2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan289 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan290 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨e2,e4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan291 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨c1,g5,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan292 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan293 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan294 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨d2,d3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c4,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan295 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e2,e4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨e1,e2,none⟩, ⟨c6,d4,none⟩], 2,
   [⟨d8,g5,none⟩, ⟨g5,f4,none⟩], .fork [
     (⟨e2,e3,none⟩, ⟨d8,g5,none⟩, .fork [
       (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)])]⟩

def plan296 : Case :=
  ⟨⟨c2,c3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan297 : Case :=
  ⟨⟨c2,c3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨d7,d6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan298 : Case :=
  ⟨⟨c2,c3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨d7,d6,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan299 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,a3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group24 := [plan288, plan289, plan290, plan291, plan292, plan293, plan294, plan295, plan296, plan297, plan298, plan299]

private theorem group24_ok : group24.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan300 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c1,b2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan301 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan302 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan303 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan304 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,f5,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan305 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩], 4,
   [⟨g8,f6,none⟩, ⟨e5,e4,none⟩, ⟨g5,d5,none⟩, ⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g4,e4,none⟩, ⟨g5,g6,none⟩, ⟨g6,e4,none⟩, ⟨b7,b5,none⟩, ⟨g5,f4,none⟩, ⟨f4,d4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
         (⟨d3,c4,none⟩, ⟨g5,d5,none⟩, .mate)])]),
     (⟨e3,f3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])])]),
     (⟨e3,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨d3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])]),
       (⟨d3,c4,none⟩, ⟨b7,b5,none⟩, .mate)]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)])]⟩

def plan306 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨g2,g4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan307 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨d7,d6,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan308 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨f4,e5,none⟩, ⟨d7,d6,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan309 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h1,h3,none⟩, ⟨b8,c6,none⟩, ⟨h3,e3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan310 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h1,h3,none⟩, ⟨b8,c6,none⟩, ⟨h3,d3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan311 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h1,h3,none⟩, ⟨b8,c6,none⟩, ⟨h3,c3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group25 := [plan300, plan301, plan302, plan303, plan304, plan305, plan306, plan307, plan308, plan309, plan310, plan311]

private theorem group25_ok : group25.all Case.check = true := by
  iterate 5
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
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    rfl
  iterate 6
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan312 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h1,h3,none⟩, ⟨b8,c6,none⟩, ⟨h3,b3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan313 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h1,h3,none⟩, ⟨b8,c6,none⟩, ⟨h3,a3,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan314 : Case :=
  ⟨⟨h2,h4,none⟩, [⟨h4,h5,none⟩, ⟨b8,c6,none⟩, ⟨h1,h4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan315 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨b8,c6,none⟩, ⟨g5,g6,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan316 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨g4,g5,none⟩, ⟨b8,c6,none⟩, ⟨g5,g6,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan317 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨c1,d2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan318 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨b1,d2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan319 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨b1,c3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan320 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan321 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨c2,c4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan322 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨c1,a3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan323 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨c1,b2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group26 := [plan312, plan313, plan314, plan315, plan316, plan317, plan318, plan319, plan320, plan321, plan322, plan323]

private theorem group26_ok : group26.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan324 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨b4,b5,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan325 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan326 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨b1,a3,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan327 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨a1,a2,none⟩, ⟨b8,c6,none⟩, ⟨g2,g4,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan328 : Case :=
  ⟨⟨g2,g4,none⟩, [⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨a4,a5,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan329 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨b8,c6,none⟩, ⟨f2,e1,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan330 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩, ⟨b8,c6,none⟩, ⟨e5,e6,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan331 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan332 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan333 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,e5,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan334 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan335 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩, ⟨b8,c6,none⟩, ⟨b2,b4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def group27 := [plan324, plan325, plan326, plan327, plan328, plan329, plan330, plan331, plan332, plan333, plan334, plan335]

private theorem group27_ok : group27.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan336 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨f4,f5,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨f8,b4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan337 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨b4,b5,none⟩, ⟨e5,f4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩], 0,
   [], .mate⟩

def plan338 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨b4,b5,none⟩, ⟨e5,f4,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan339 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨d1,d2,none⟩, ⟨d8,g5,none⟩], 4,
   [⟨g8,f6,none⟩, ⟨e5,e4,none⟩, ⟨g5,d5,none⟩, ⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g4,e4,none⟩, ⟨g5,g6,none⟩, ⟨g6,e4,none⟩, ⟨b7,b5,none⟩, ⟨d5,c4,none⟩, ⟨g5,f4,none⟩, ⟨f4,d4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
         (⟨d3,c4,none⟩, ⟨g5,d5,none⟩, .mate)])]),
     (⟨e3,f3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])])]),
     (⟨e3,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨d3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])]),
       (⟨d3,c4,none⟩, ⟨b7,b5,none⟩, .fork [
         (⟨c4,b3,none⟩, ⟨g5,d5,none⟩, .fork [
           (⟨c2,c4,none⟩, ⟨d5,c4,none⟩, .mate)])])]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)])]⟩

def plan340 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨c1,d2,none⟩, ⟨d8,g5,none⟩], 4,
   [⟨g8,f6,none⟩, ⟨c6,d4,none⟩, ⟨e5,e4,none⟩, ⟨g5,d5,none⟩, ⟨g5,c5,none⟩, ⟨d7,d5,none⟩, ⟨g5,g6,none⟩, ⟨g6,e4,none⟩, ⟨b7,b5,none⟩, ⟨d5,c4,none⟩, ⟨g5,f4,none⟩, ⟨f4,d4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate),
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
         (⟨d3,c4,none⟩, ⟨g5,d5,none⟩, .mate)])]),
     (⟨e3,f3,none⟩, ⟨c6,d4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
         (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
           (⟨d3,d4,none⟩, ⟨g5,c5,none⟩, .mate),
           (⟨d3,c4,none⟩, ⟨g5,c5,none⟩, .mate)])])]),
     (⟨e3,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨d3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨c6,d4,none⟩, .mate),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])]),
       (⟨d3,c4,none⟩, ⟨b7,b5,none⟩, .fork [
         (⟨c4,b3,none⟩, ⟨g5,d5,none⟩, .fork [
           (⟨c2,c4,none⟩, ⟨d5,c4,none⟩, .mate)])])]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)])]⟩

def plan341 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨b8,c6,none⟩, ⟨d2,e3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a3,none⟩, ⟨d8,g5,none⟩], 4,
   [⟨g8,f6,none⟩, ⟨e5,e4,none⟩, ⟨g5,d5,none⟩, ⟨d7,d5,none⟩, ⟨g5,g4,none⟩, ⟨g4,e4,none⟩, ⟨g5,g6,none⟩, ⟨g6,e4,none⟩, ⟨b7,b5,none⟩, ⟨d5,c4,none⟩, ⟨g5,f4,none⟩, ⟨f4,d4,none⟩], .fork [
     (⟨e3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
       (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
         (⟨d3,c4,none⟩, ⟨g5,d5,none⟩, .mate)])]),
     (⟨e3,f3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨f3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])])]),
     (⟨e3,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨d3,e4,none⟩, ⟨d7,d5,none⟩, .fork [
         (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
           (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)]),
         (⟨e4,d3,none⟩, ⟨g5,g6,none⟩, .fork [
           (⟨d3,e3,none⟩, ⟨g6,e4,none⟩, .mate),
           (⟨e2,e4,none⟩, ⟨g6,e4,none⟩, .mate)])]),
       (⟨d3,c4,none⟩, ⟨b7,b5,none⟩, .fork [
         (⟨c4,b3,none⟩, ⟨g5,d5,none⟩, .fork [
           (⟨c2,c4,none⟩, ⟨d5,c4,none⟩, .mate)])])]),
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .fork [
       (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)])]⟩

def plan342 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨c1,g5,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨d8,g5,none⟩, ⟨d1,c1,none⟩, ⟨g5,c1,none⟩], 0,
   [], .mate⟩

def group28 := [plan336, plan337, plan338, plan339, plan340, plan341, plan342]

private theorem group28_ok : group28.all Case.check = true := by
  iterate 3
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
    · as_aux_lemma => decide +kernel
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
      · as_aux_lemma => decide +kernel
      rfl
    apply cons
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    rfl
  iterate 1
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plans := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28].flatten

theorem passed : plans.all Case.check = true := by
  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,
    group0_ok, group1_ok, group2_ok, group3_ok, group4_ok, group5_ok, group6_ok, group7_ok, group8_ok, group9_ok, group10_ok, group11_ok, group12_ok, group13_ok, group14_ok, group15_ok, group16_ok, group17_ok, group18_ok, group19_ok, group20_ok, group21_ok, group22_ok, group23_ok, group24_ok, group25_ok, group26_ok, group27_ok, group28_ok, List.all_nil, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Finish.Guard
