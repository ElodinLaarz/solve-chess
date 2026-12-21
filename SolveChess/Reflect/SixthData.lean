import SolveChess.Reflect.Escape
import SolveChess.Reflect.FinishProof

/-! # Branches exported by checks/sixth_audit.py -/

namespace SolveChess.Reflect.Split.Develop.Finish.SixthSole

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def plan0 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨f8,c5,none⟩, ⟨f2,f3,none⟩, ⟨e5,e4,none⟩, ⟨f3,e4,none⟩, ⟨h4,e7,none⟩, ⟨e4,d3,none⟩, ⟨e7,d6,none⟩], 3,
   [⟨d6,d4,none⟩, ⟨d4,b4,none⟩, ⟨g8,f6,none⟩, ⟨d6,d5,none⟩, ⟨d5,e4,none⟩], .fork [
     (⟨d3,c3,none⟩, ⟨d6,d4,none⟩, .fork [
       (⟨c3,b3,none⟩, ⟨d4,b4,none⟩, .mate)]),
     (⟨d3,c4,none⟩, ⟨d6,d4,none⟩, .fork [
       (⟨c4,b3,none⟩, ⟨d4,b4,none⟩, .mate),
       (⟨c4,b5,none⟩, ⟨d4,b4,none⟩, .mate)]),
     (⟨d3,e4,none⟩, ⟨g8,f6,none⟩, .fork [
       (⟨e4,f3,none⟩, ⟨d6,d5,none⟩, .fork [
         (⟨e2,e4,none⟩, ⟨d5,e4,none⟩, .mate)]),
       (⟨e4,f5,none⟩, ⟨d6,d5,none⟩, .mate)])]⟩

def plan1 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨f8,c5,none⟩, ⟨f2,f3,none⟩, ⟨e5,e4,none⟩, ⟨f3,e4,none⟩, ⟨h4,e7,none⟩, ⟨e4,d5,none⟩, ⟨b7,b5,none⟩], 1,
   [⟨g8,f6,none⟩, ⟨e7,d6,none⟩], .fork [
     (⟨d1,e1,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨b1,a3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨b1,c3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨g1,f3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨g1,h3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨f1,g2,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨f1,h3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨a2,a3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨a2,a4,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨b2,b3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨b2,b4,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨c2,c3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨c2,c4,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨d2,d3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨d2,d4,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨e2,e3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨e2,e4,none⟩, ⟨e7,d6,none⟩, .mate),
     (⟨h2,h3,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨h2,h4,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨g3,g4,none⟩, ⟨g8,f6,none⟩, .mate),
     (⟨f4,f5,none⟩, ⟨g8,f6,none⟩, .mate)]⟩

def plan2 : Case :=
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨f8,c5,none⟩, ⟨f2,f3,none⟩, ⟨e5,e4,none⟩, ⟨f3,e4,none⟩, ⟨h4,e7,none⟩, ⟨e4,f5,none⟩, ⟨g8,h6,none⟩], 0,
   [], .mate⟩

def plan3 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e3,none⟩, ⟨d8,h4,none⟩, ⟨f1,d3,none⟩, ⟨b4,d2,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩, ⟨e2,f1,none⟩, ⟨g4,d1,none⟩], 0,
   [], .mate⟩

def plan4 : Case :=
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e3,none⟩, ⟨d8,h4,none⟩, ⟨f1,d3,none⟩, ⟨b4,d2,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩, ⟨f2,f3,none⟩, ⟨g4,g2,none⟩], 0,
   [], .mate⟩

def group0 := [plan0, plan1, plan2, plan3, plan4]

private theorem group0_ok : group0.all Case.check = true := by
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
  iterate 3
    apply one
    · as_aux_lemma => decide +kernel
  rfl

def plans := [group0].flatten

theorem passed : plans.all Case.check = true := by
  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,
    group0_ok, List.all_nil, Bool.and_self]

end SolveChess.Reflect.Split.Develop.Finish.SixthSole

namespace SolveChess.Reflect.Split.Develop.Escape.AfterFive

open Square Finish.SixthSole

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def choices : List Choice := [
  ⟨⟨f2,f4,none⟩, [⟨e1,f2,none⟩, ⟨d8,h4,none⟩, ⟨g2,g3,none⟩, ⟨f8,c5,none⟩, ⟨f2,f3,none⟩, ⟨e5,e4,none⟩, ⟨f3,e4,none⟩, ⟨h4,e7,none⟩],
   ⟨e4,f3,none⟩, [plan0, plan1, plan2]⟩,
  ⟨⟨g1,f3,none⟩, [⟨f3,h4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e3,none⟩, ⟨d8,h4,none⟩, ⟨f1,d3,none⟩, ⟨b4,d2,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩],
   ⟨e2,d2,none⟩, [plan3, plan4]⟩]

theorem checked : choices.all Choice.check = true := by
  iterate 2
    apply Escape.cons
    · as_aux_lemma => decide +kernel
  rfl

theorem both {x : Choice} (mem : x ∈ choices) :
    Result .white x.direct x.keep ∧ Result .black x.split (move x.keep) := by
  refine pair (List.all_eq_true.mp checked x mem) ?_
  apply List.all_eq_true.mpr
  intro y h
  have all : choices.flatMap Choice.answers = Finish.SixthSole.plans := rfl
  apply List.all_eq_true.mp Finish.SixthSole.passed
  rw [← all]
  exact List.mem_flatMap.mpr ⟨x, mem, h⟩

end SolveChess.Reflect.Split.Develop.Escape.AfterFive
