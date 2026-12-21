import SolveChess.Reflect.Pressure

/-! # Two consecutive checks in the first four attacking turns

After the e-file opening, the second attack cannot check. On the third, only a checking
move needs a reply. Try ten possible escapes and check that
there is no legal check on the fourth turn after the escape.
-/

namespace SolveChess.Reflect.Split.Develop.Early

open Square Horizon

def second (b : Board) : Move :=
  if b h5 == some ⟨.white, .queen⟩ then ⟨d8,e7,none⟩
  else if b f3 == some ⟨.white, .queen⟩ then ⟨g8,h6,none⟩ else ⟨b8,c6,none⟩

def hints : List Move :=
  [⟨f8,d6,none⟩, ⟨d8,c7,none⟩, ⟨e8,e7,none⟩, ⟨f7,e6,none⟩, ⟨g8,f6,none⟩,
   ⟨e7,f7,none⟩, ⟨e8,d7,none⟩, ⟨h6,f7,none⟩, ⟨e8,f7,none⟩, ⟨d8,d7,none⟩]

def silent (p : Position) := (Horizon.attacks p).all fun m =>
  cost (applyMove p m) == 1 || !okMove p m

def interrupt (p : Position) :=
  p.sideToMove == .white && p.enPassant.isNone &&
  Square.all.all (fun s => s == e8 || p.board s != some ⟨.black,.king⟩) &&
  (Horizon.attacks p).all fun m =>
    let q := applyMove p m
    (!decide (IsCastleMove p m) && !Fast.fastIsAttacked q.board .white e8) ||
      hints.any (fun d => okMove q d && silent (applyMove q d)) || !okMove p m

def early (a : Move) : Bool :=
  let p := direct 4 a
  (Horizon.attacks p).all fun m =>
    let q := applyMove p m
    let d := second q.board
    (cost q == 1 && okMove q d && interrupt (applyMove q d)) || !okMove p m

set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
set_option Elab.async false

private theorem splitFirst {f : Move → Bool} {ms : List Move}
    (front : (ms.take 1).all f = true)
    (rest : (ms.drop 1).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 1 ms, List.all_append, front, rest]
  rfl

theorem all : (fastLegalMoves initialPosition).all early = true := by
  iterate 19
    apply splitFirst
    · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Reflect.Split.Develop.Early
