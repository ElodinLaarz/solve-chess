import SolveChess.Reflect.Circuit
import SolveChess.Reflect.ConvergePlay
import SolveChess.Reflect.Rejoin
import SolveChess.Reflect.ReplayParts

/-! Either castling alternative suffices for the common exit. -/

namespace SolveChess.Reflect.Split.Develop.Converge.Minimum

open Square Bounds Horizon Frozen OpeningReplay

set_option maxHeartbeats 120000000
set_option maxRecDepth 36000

def common : Converge.Request :=
  ⟨⟨a2,a4,none⟩, [⟨e2,e3,none⟩, ⟨f8,b4,none⟩, ⟨d1,g4,none⟩, ⟨b8,c6,none⟩,
    ⟨e1,d1,none⟩, ⟨e5,e4,none⟩, ⟨d1,e1,none⟩, ⟨c6,b8,none⟩, ⟨h2,h3,none⟩], 0⟩

def queen : Converge.Request :=
  ⟨⟨h2,h3,none⟩, [⟨h1,h2,none⟩, ⟨f8,b4,none⟩, ⟨h2,h1,none⟩, ⟨d8,g5,none⟩,
    ⟨e2,e3,none⟩, ⟨g5,d8,none⟩, ⟨d1,g4,none⟩, ⟨e5,e4,none⟩, ⟨a2,a4,none⟩], 0⟩

def king : Converge.Request :=
  ⟨⟨a2,a4,none⟩, [⟨a1,a2,none⟩, ⟨f8,b4,none⟩, ⟨a2,a1,none⟩, ⟨d8,g5,none⟩,
    ⟨e2,e3,none⟩, ⟨g5,d8,none⟩, ⟨d1,g4,none⟩, ⟨e5,e4,none⟩, ⟨h2,h3,none⟩], 0⟩

def later : Converge.Request :=
  ⟨⟨b1,c3,none⟩, [⟨h2,h3,none⟩, ⟨f8,b4,none⟩, ⟨a2,a4,none⟩, ⟨b8,c6,none⟩,
    ⟨e2,e3,none⟩, ⟨c6,b8,none⟩, ⟨d1,g4,none⟩, ⟨e5,e4,none⟩, ⟨c3,b1,none⟩], 1⟩

/-- Restoring both rights would suffice at clock one, but this particular
    request cannot be used directly at zero. -/
theorem late :
    Reuse.castling (Table.ofList [later.entry]) common.entry.position 1 = true ∧
    Reuse.castling (Table.ofList [later.entry]) common.entry.position 0 = false := by
  decide +kernel

private def exactBound : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
private def defense := Reuse.stronger exactBound

private theorem transfer {x : Converge.Request}
    (checked : Reuse.pair x.entry x.first x.tail = true)
    (canUse : Reuse.castling (Table.ofList [x.entry]) common.entry.position 0 = true)
    (safe : AtEither x) : defense.bound common.entry.position = 0 := by
  have done : answers exactBound.bound (Table.ofList [x.entry]) = true := by
    simp only [answers, Table.ofList, List.toList_toArray, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq]
    exact Reuse.paidAtPair checked safe
  exact Nat.eq_zero_of_le_zero (Reuse.borrow (d := exactBound) done canUse)

-- A cooperative route to mate rules out an automatic dead position.
private def witness : List Move := [⟨d8,h4,none⟩, ⟨g4,h4,none⟩, ⟨e8,f8,none⟩, ⟨h4,d8,none⟩]

private def live (x : Converge.Request) : Bool :=
  Reuse.pair x.entry x.first x.tail &&
  Circuit.route (endOf x.direct).position witness &&
  Circuit.route (endOf x.other).position (witness.map Reflect.move)

private theorem passed : live common = true ∧ live queen = true ∧ live king = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def Reached (x : Converge.Request) : Prop :=
  ReachableState (endOf x.direct) ∧ ReachableState (endOf x.other)

private theorem reached {x : Converge.Request} (ok : live x = true) : Reached x := by
  simp only [live, Bool.and_eq_true] at ok
  have paths := Reuse.paired ok.1.1
  simp only [pairOK, Bool.and_eq_true] at paths
  obtain ⟨⟨⟨⟨⟨⟨⟨a, one⟩, _⟩, _⟩, b⟩, two⟩, _⟩, _⟩ := paths
  exact ⟨.replay .initial (OpeningCertificate.legal_to_live a one
      (OpeningCertificate.live_of_path (Circuit.route_iff.mp ok.1.2))),
    .replay .initial (OpeningCertificate.legal_to_live b two
      (OpeningCertificate.live_of_path (Circuit.route_iff.mp ok.2)))⟩

theorem reachable : Reached common ∧ Reached queen ∧ Reached king ∧ Reached later :=
  ⟨reached passed.1, reached passed.2.1, reached passed.2.2, reached (by decide +kernel)⟩

private theorem paired {x : Converge.Request} (h : live x = true) :
    Reuse.pair x.entry x.first x.tail = true := by
  simp only [live, Bool.and_eq_true] at h
  exact h.1.1

/-- Either rook history in either order supplies the king history in both orders.
    The last pawn move resets the clock, so the result holds even at clock zero. -/
theorem sufficient (safe : AtEither queen ∨ AtEither king) :
    ∀ n history,
      ForcesAtLeastDraw .black (resume .white defense.bound)
        ⟨(endOf common.direct).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (resume .black (defense.bound ∘ pos))
        ⟨(endOf common.other).position,n,history⟩ := by
  have low : defense.bound common.entry.position = 0 := by
    rcases safe with h | h
    · exact transfer (paired passed.2.1) (by decide +kernel) h
    · exact transfer (paired passed.2.2) (by decide +kernel) h
  have same : positionKey (pos (endOf common.other).position) =
      positionKey common.entry.position := sameKey_iff.mp (by decide +kernel)
  intro n history
  refine ⟨Replay.Part.hold n history defense.valid low ?_,
    Replay.Part.hold n history (Reflect.upper defense.valid) ?_ ?_⟩
  · exact ⟨_,Contact.legal_ok (m := ⟨g8,f6,none⟩) (by decide +kernel)⟩
  · rw [Function.comp_apply, defense.respects _ _ same, low]
  · exact ⟨_,Contact.legal_ok (m := ⟨g1,f3,none⟩) (by decide +kernel)⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Minimum.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachable

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Minimum.sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sufficient

end SolveChess.Reflect.Split.Develop.Converge.Minimum
