import SolveChess.Reflect.FinishData

/-! # Kernel replay of the closing counterattacks

Split the largest proof at the first two decisions so each kernel
reduction checks only a small subtree.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def branch (p : Position) (ms : List Move) (n : Nat) (e : Move × Move × Tree) :=
  let (a,d,t) := e
  let q := applyMove p a
  ms.contains d && okMove q d && accepts ms n (applyMove q d) t

theorem fork {p : Position} {ms : List Move} {n : Nat} {es : List (Move × Move × Tree)}
    (seen : (!(fastLegalMoves p).isEmpty &&
      (fastLegalMoves p).all fun a => es.any fun e => e.1 == a) = true)
    (arms : es.all (branch p ms n) = true) :
    accepts ms (n+1) p (.fork es) = true :=
  (Bool.and_eq_true _ _).mpr ⟨seen, arms⟩

theorem cons {p : Position} {ms : List Move} {n : Nat} {es : List (Move × Move × Tree)}
    {a d : Move} {t : Tree}
    (leg : (ms.contains d && okMove (applyMove p a) d) = true)
    (next : accepts ms n (applyMove (applyMove p a) d) t = true)
    (rest : es.all (branch p ms n) = true) :
    ((a,d,t) :: es).all (branch p ms n) = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨leg, next⟩, rest⟩

private theorem longest : exit11.check = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
  · as_aux_lemma => decide +kernel
  apply fork
  · as_aux_lemma => decide +kernel
  iterate 3
    apply cons
    · as_aux_lemma => decide +kernel
    · apply fork
      · as_aux_lemma => decide +kernel
      repeat
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      rfl
  rfl

theorem one {x : Case} {xs : List Case} (hit : x.check = true)
    (rest : xs.all Case.check = true) : (x :: xs).all Case.check = true :=
  (Bool.and_eq_true _ _).mpr ⟨hit, rest⟩

theorem passed : cases.all Case.check = true := by
  iterate 11
    apply one
    · as_aux_lemma => decide +kernel
  apply one longest
  apply one
  · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Reflect.Split.Develop.Finish
