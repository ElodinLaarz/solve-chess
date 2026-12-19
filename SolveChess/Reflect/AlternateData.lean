import SolveChess.Reflect.FinishProof

/-! # Branches exported by checks/combine.py -/

namespace SolveChess.Reflect.Split.Develop.Finish.Alternate

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def plan0 : Case :=
  ⟨⟨b2,b4,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan1 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan2 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan3 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨f2,f4,none⟩, ⟨b8,c6,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨c6,b4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨c6,b4,none⟩, .mate)]⟩

def plan4 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨a1,a2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan5 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan6 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan7 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan8 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan9 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan10 : Case :=
  ⟨⟨a2,a4,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan11 : Case :=
  ⟨⟨c2,c3,none⟩, [⟨a2,a4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f3,none⟩, ⟨c6,b8,none⟩, ⟨h2,h3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group0 := [plan0, plan1, plan2, plan3, plan4, plan5, plan6, plan7, plan8, plan9, plan10, plan11]

private theorem group0_ok : group0.all Case.check = true := by
  iterate 12
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan12 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨c6,b8,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan13 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨f2,f4,none⟩, ⟨f8,b4,none⟩, ⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨f2,e3,none⟩, ⟨h4,f4,none⟩], 1,
   [⟨f4,d4,none⟩], .fork [
     (⟨e3,d3,none⟩, ⟨f4,d4,none⟩, .mate)]⟩

def plan14 : Case :=
  ⟨⟨d2,d3,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,e4,none⟩, ⟨g8,f6,none⟩], 2,
   [⟨g5,g4,none⟩, ⟨f6,d5,none⟩], .fork [
     (⟨e4,f3,none⟩, ⟨g5,g4,none⟩, .fork [
       (⟨f3,e3,none⟩, ⟨f6,d5,none⟩, .mate)])]⟩

def plan15 : Case :=
  ⟨⟨e2,e4,none⟩, [⟨f1,d3,none⟩, ⟨b8,c6,none⟩, ⟨e1,e2,none⟩, ⟨c6,d4,none⟩, ⟨e2,e3,none⟩, ⟨d8,g5,none⟩], 1,
   [⟨g5,f4,none⟩], .fork [
     (⟨f2,f4,none⟩, ⟨g5,f4,none⟩, .mate)]⟩

def plan16 : Case :=
  ⟨⟨d2,d4,none⟩, [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,e3,none⟩, ⟨d8,g5,none⟩, ⟨e3,e4,none⟩, ⟨g8,f6,none⟩], 5,
   [⟨e5,e4,none⟩, ⟨g5,d5,none⟩, ⟨b8,c6,none⟩, ⟨d5,a5,none⟩, ⟨a5,b4,none⟩], .fork [
     (⟨e4,f3,none⟩, ⟨e5,e4,none⟩, .mate),
     (⟨e4,d3,none⟩, ⟨e5,e4,none⟩, .fork [
       (⟨d3,c4,none⟩, ⟨g5,d5,none⟩, .fork [
         (⟨c4,b4,none⟩, ⟨b8,c6,none⟩, .fork [
           (⟨b4,a4,none⟩, ⟨d5,a5,none⟩, .fork [
             (⟨a4,b3,none⟩, ⟨a5,b4,none⟩, .mate)]),
           (⟨b4,c3,none⟩, ⟨d5,a5,none⟩, .fork [
             (⟨c3,c4,none⟩, ⟨a5,b4,none⟩, .mate),
             (⟨c3,b3,none⟩, ⟨a5,b4,none⟩, .mate),
             (⟨b2,b4,none⟩, ⟨a5,b4,none⟩, .mate)]),
           (⟨b4,a3,none⟩, ⟨d5,a5,none⟩, .fork [
             (⟨a3,b3,none⟩, ⟨a5,b4,none⟩, .mate)])])])])]⟩

def plan17 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨a1,a2,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan18 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨b2,b3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan19 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan20 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan21 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨a2,a3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan22 : Case :=
  ⟨⟨b2,b3,none⟩, [⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan23 : Case :=
  ⟨⟨c2,c3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨a2,a4,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group1 := [plan12, plan13, plan14, plan15, plan16, plan17, plan18, plan19, plan20, plan21, plan22, plan23]

private theorem group1_ok : group1.all Case.check = true := by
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
        rfl
      rfl
    rfl
  iterate 7
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plan24 : Case :=
  ⟨⟨a2,a3,none⟩, [⟨h2,h3,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨c6,b8,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan25 : Case :=
  ⟨⟨h2,h3,none⟩, [⟨e2,e4,none⟩, ⟨b8,c6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨h4,g3,none⟩], 1,
   [⟨c6,d4,none⟩], .fork [
     (⟨e1,e2,none⟩, ⟨c6,d4,none⟩, .mate)]⟩

def plan26 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨a3,b5,none⟩, ⟨b8,a6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan27 : Case :=
  ⟨⟨b1,a3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨a3,b5,none⟩, ⟨b8,a6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan28 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨c3,d5,none⟩, ⟨b8,a6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan29 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,d6,none⟩, ⟨f2,f3,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan30 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨c3,d5,none⟩, ⟨b8,a6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def plan31 : Case :=
  ⟨⟨b1,c3,none⟩, [⟨c3,d5,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨f8,d6,none⟩, ⟨f2,f4,none⟩, ⟨d8,h4,none⟩], 1,
   [⟨h4,g3,none⟩], .fork [
     (⟨g2,g3,none⟩, ⟨h4,g3,none⟩, .mate)]⟩

def group2 := [plan24, plan25, plan26, plan27, plan28, plan29, plan30, plan31]

private theorem group2_ok : group2.all Case.check = true := by
  iterate 8
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plans := [group0, group1, group2].flatten

theorem passed : plans.all Case.check = true := by
  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,
    group0_ok, group1_ok, group2_ok, List.all_nil, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Finish.Alternate
