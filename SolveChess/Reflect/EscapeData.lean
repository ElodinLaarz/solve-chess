import SolveChess.Reflect.Escape
import SolveChess.Reflect.FinishProof

/-! # Branches exported by checks/escape.py -/

namespace SolveChess.Reflect.Split.Develop.Finish.Sole

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def plan0 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 0,
   [], .mate⟩

def plan1 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan2 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan3 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 0,
   [], .mate⟩

def plan4 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan5 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan6 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨a2,a3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan7 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨a2,a3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan8 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨a2,a4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan9 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨a2,a4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan10 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b1,a3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan11 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b1,a3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def group0 := [plan0, plan1, plan2, plan3, plan4, plan5, plan6, plan7, plan8, plan9, plan10, plan11]

private theorem group0_ok : group0.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan12 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b1,c3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan13 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b1,c3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan14 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b2,b3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan15 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b2,b3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan16 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b2,b4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan17 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b2,b4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan18 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨d1,c2,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan19 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨d1,c2,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan20 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨h2,h3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,d4,none⟩], 1,
   [⟨d4,f4,none⟩], .fork [
     (⟨e3,f3,none⟩, ⟨d4,f4,none⟩, .mate)]⟩

def plan21 : Case :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨h2,h3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,f3,none⟩, ⟨h4,f4,none⟩], 0,
   [], .mate⟩

def plan22 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,d3,none⟩, ⟨e5,e4,none⟩, ⟨d3,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,e4,none⟩, ⟨d7,d5,none⟩], 2,
   [⟨g5,f5,none⟩, ⟨f5,e4,none⟩, ⟨g5,g4,none⟩, ⟨g4,e4,none⟩], .fork [
     (⟨e4,d3,none⟩, ⟨g5,f5,none⟩, .fork [
       (⟨e2,e4,none⟩, ⟨f5,e4,none⟩, .mate),
       (⟨d3,e3,none⟩, ⟨f5,e4,none⟩, .mate)]),
     (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
       (⟨f3,e3,none⟩, ⟨g4,e4,none⟩, .mate)])]⟩

def plan23 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩, ⟨e1,d1,none⟩, ⟨f2,f1,none⟩], 0,
   [], .mate⟩

def group1 := [plan12, plan13, plan14, plan15, plan16, plan17, plan18, plan19, plan20, plan21, plan22, plan23]

private theorem group1_ok : group1.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan24 : Case :=
  ⟨⟨e2,e3,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩, ⟨e1,d1,none⟩, ⟨f2,f1,none⟩], 0,
   [], .mate⟩

def plan25 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩, ⟨e1,d1,none⟩, ⟨f2,f1,none⟩], 0,
   [], .mate⟩

def plan26 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩, ⟨e1,d1,none⟩, ⟨f2,f1,none⟩], 0,
   [], .mate⟩

def plan27 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨e2,e3,none⟩, ⟨h4,f4,none⟩, ⟨e3,e2,none⟩, ⟨f4,e4,none⟩], 0,
   [], .mate⟩

def group2 := [plan24, plan25, plan26, plan27]

private theorem group2_ok : group2.all Case.check = true := by
  iterate 4
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plans := [group0, group1, group2].flatten

theorem passed : plans.all Case.check = true := by
  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,
    group0_ok, group1_ok, group2_ok, List.all_nil, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Finish.Sole

namespace SolveChess.Reflect.Split.Develop.Escape

open Square Finish.Sole

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def choices : List Choice := [
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan0]⟩,
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan1, plan2]⟩,
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan3]⟩,
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨c6,b8,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan4, plan5]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨a2,a3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan6, plan7]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨a2,a4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan8, plan9]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b1,a3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan10, plan11]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b1,c3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan12, plan13]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b2,b3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan14, plan15]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨b2,b4,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan16, plan17]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨d1,c2,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan18, plan19]⟩,
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨h2,h3,none⟩, ⟨c5,f2,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩],
   ⟨g2,g3,none⟩, [plan20, plan21]⟩,
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,d3,none⟩, ⟨e5,e4,none⟩, ⟨d3,e3,none⟩, ⟨d8,g5,none⟩],
   ⟨f2,f4,none⟩, [plan22]⟩,
  ⟨⟨e2,e3,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩],
   ⟨e1,f2,none⟩, [plan23]⟩,
  ⟨⟨e2,e3,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩],
   ⟨e1,f2,none⟩, [plan24]⟩,
  ⟨⟨e2,e4,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩],
   ⟨e1,f2,none⟩, [plan25]⟩,
  ⟨⟨e2,e4,none⟩, [⟨d1,e2,none⟩, ⟨f8,b4,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩, ⟨e2,f2,none⟩, ⟨h4,f2,none⟩],
   ⟨e1,f2,none⟩, [plan26]⟩,
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c3,none⟩, ⟨d8,h4,none⟩, ⟨e2,e3,none⟩, ⟨h4,f4,none⟩],
   ⟨e3,d3,none⟩, [plan27]⟩]

theorem checked : choices.all Choice.check = true := by
  iterate 18
    apply Escape.cons
    · as_aux_lemma => decide +kernel
  rfl

theorem both {x : Choice} (mem : x ∈ choices) :
    Result .white x.direct x.keep ∧ Result .black x.split (move x.keep) := by
  refine pair (List.all_eq_true.mp checked x mem) ?_
  apply List.all_eq_true.mpr
  intro y h
  have all : choices.flatMap Choice.answers = Finish.Sole.plans := rfl
  apply List.all_eq_true.mp Finish.Sole.passed
  rw [← all]
  exact List.mem_flatMap.mpr ⟨x, mem, h⟩

end SolveChess.Reflect.Split.Develop.Escape
