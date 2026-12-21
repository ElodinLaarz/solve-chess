import Collection
import SolveChess.Reflect.ForcedReset

/-! The smallest tree gives a win on every reachable ongoing arrival. -/

namespace SolveChess.Reflect.Split.Develop.Threats.Collection

open Finish EntryClock Horizon OpeningCertificate

set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option Elab.async false

theorem anyArrival :
    Transfers .black attack0.plan.direct (Ranked.play .black (scores attacks)) 16 ∧
    Transfers .white attack0.plan.split (Ranked.play .white (scores attacks ∘ pos)) 16 := by
  have result := EntryClock.both (xs := attacks) (x := attack0) (by simp [attacks])
  exact ⟨result.1.1 (by decide +kernel), result.2.1 (by decide +kernel)⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Threats.Collection.anyArrival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms anyArrival
/-- info: 'SolveChess.Reflect.Split.Develop.Finish.EntryClock.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EntryClock.both
/-- info: 'SolveChess.Reflect.Split.Develop.Finish.EntryClock.forcedDeadline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms EntryClock.forcedDeadline
/-- info: 'SolveChess.Contact.window_guarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Contact.window_guarantees
/-- info: 'SolveChess.Contact.reset_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Contact.reset_test
/-- info: 'SolveChess.Contact.window_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Contact.window_bound

end SolveChess.Reflect.Split.Develop.Threats.Collection
