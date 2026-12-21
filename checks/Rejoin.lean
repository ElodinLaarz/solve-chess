import SolveChess.Reflect.ConvergePlay
import SolveChess.Reflect.Protected
import SolveChess.Reflect.Compel
import SolveChess.Reflect.Rejoin

/-! A bishop sacrifice gives two returns and a perpetual. -/

namespace SolveChess.Reflect.Split.Develop.Converge.Rejoin

open Square Bounds Horizon Frozen OpeningReplay

set_option maxRecDepth 36000
set_option maxHeartbeats 150000000
set_option Elab.async false

def start : Request :=
  ⟨⟨c2,c3,none⟩, [⟨g2,g4,none⟩,⟨b8,c6,none⟩,⟨c3,c4,none⟩,⟨f8,b4,none⟩,
    ⟨c4,c5,none⟩,⟨c6,b8,none⟩,⟨d1,b3,none⟩,⟨b4,c5,none⟩,⟨b3,d1,none⟩], 1⟩

def earlier (sq : Square) : Request :=
  ⟨⟨c2,c4,none⟩, [⟨c4,c5,none⟩,⟨f8,c5,none⟩,⟨g2,g4,none⟩,⟨c5,f2,none⟩,
    ⟨e1,f2,none⟩,⟨d8,h4,none⟩,⟨f2,sq,none⟩], 2⟩

def take : List Move := [⟨c5,f2,none⟩,⟨e1,f2,none⟩,⟨d8,h4,none⟩]
def escape := take ++ [⟨f2,g2,none⟩]
def fileG := escape ++ [⟨h4,g4,none⟩]
def fileH := fileG ++ [⟨g2,f2,none⟩,⟨g4,h4,none⟩]
def fileD := fileH ++ [⟨f2,e3,none⟩,⟨h4,d4,none⟩]
def fileF := fileH ++ [⟨f2,f3,none⟩,⟨h4,f4,none⟩]

def atPath (ms : List Move) := ms.foldl stepState (endOf start.direct)

/-- Four checked White turns suffice, including the escapes to e3 and f3. -/
def cycle := Table.ofList ([fileG,fileH,fileD,fileF].map fun ms =>
  ⟨(atPath ms).position,0⟩)

theorem closed : Protected.check cycle = true := by decide +kernel

theorem perpetual (n history) :
    ForcesAtLeastDraw .black (Protected.play cycle .white)
      ⟨(atPath fileG).position,n,history⟩ ∧
    ForcesAtLeastDraw .white (Protected.play cycle .black)
      ⟨(endOf (start.other ++ fileG.map move)).position,n,history⟩ :=
  ⟨Protected.holds (c := .white) (s := ⟨(atPath fileG).position,n,history⟩)
    closed (by dsimp only; decide +kernel),
   Protected.holds (c := .black)
    (s := ⟨(endOf (start.other ++ fileG.map move)).position,n,history⟩)
    closed (by dsimp only; decide +kernel)⟩

def route : Branch :=
  ⟨start, ⟨c5,f2,none⟩,
   [take.take 1, take.take 2, take, escape, fileG, fileG ++ [⟨g2,f2,none⟩],
    fileH, fileH ++ [⟨f2,g2,none⟩], fileH ++ [⟨f2,e3,none⟩], fileH ++ [⟨f2,f3,none⟩],
    fileD, fileF, fileD ++ [⟨e3,f3,none⟩], fileF ++ [⟨f3,g2,none⟩]]⟩

def pair : Group := ⟨[earlier e3, earlier f3], [route]⟩

theorem passed : pair.check = true := by decide +kernel

def checked : Verified := ⟨pair, passed⟩

theorem fresh : histories [checked] = true := by decide +kernel

private def link : Link := ⟨route, pair.goals,
  List.all_eq_true.mp ((Bool.and_eq_true _ _).mp passed).2 route (by simp [pair])⟩

private theorem listed : link ∈ links [checked] := by
  apply List.mem_flatMap.mpr
  refine ⟨checked, .head _, List.mem_map.mpr ?_⟩
  exact ⟨⟨route,by simp [checked,pair]⟩, List.mem_attach _ _, rfl⟩

theorem playBoth {d : Defense} (paid : answers d.bound (targets [checked]) = true) :
    ForcesAtLeastDraw .black (resume .white (together paid).bound) (endOf start.direct) ∧
    ForcesAtLeastDraw .white (resume .black ((together paid).bound ∘ pos)) (endOf start.other) :=
  players paid listed

/-- The two providers can be proved independently, each in either opening order. -/
theorem sufficient (left : AtEither (earlier e3)) (right : AtEither (earlier f3)) :
    (∃ g, ForcesAtLeastDraw .black g (endOf start.direct)) ∧
    (∃ g, ForcesAtLeastDraw .white g (endOf start.other)) := by
  obtain ⟨d,h⟩ := (individual fresh).mpr (by
    intro g hg x hx
    obtain rfl := List.mem_singleton.mp hg
    simp only [checked,pair,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact left
    · exact right)
  exact ⟨⟨_, (playBoth h).1⟩, ⟨_, (playBoth h).2⟩⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Rejoin.perpetual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms perpetual
/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Rejoin.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sufficient
/-- info: 'SolveChess.Reflect.Split.Develop.Reuse.fromPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reuse.fromPairs

/-- Withholding this shared pair costs the search thirteen first moves. -/
def target : Request :=
  ⟨⟨a2,a3,none⟩, [⟨c2,c3,none⟩,⟨b8,c6,none⟩,⟨e2,e4,none⟩,⟨d8,h4,none⟩,
    ⟨g2,g4,none⟩,⟨h4,d8,none⟩,⟨a3,a4,none⟩,⟨c6,b8,none⟩,⟨f2,f4,none⟩,
    ⟨d8,h4,none⟩,⟨e1,e2,none⟩], 2⟩

def backed (f : Move → Move) : Compel.Plan :=
  .fork [
    (f ⟨h4,h2,none⟩, f ⟨h1,h2,none⟩, .leaf ([⟨b8,a6,none⟩,⟨e2,e1,none⟩,⟨a6,b4,none⟩,⟨g1,e2,none⟩,⟨b4,d3,none⟩].map f)),
    (f ⟨h4,g4,none⟩, f ⟨g1,f3,none⟩, .fork [
      (f ⟨g4,f3,none⟩, f ⟨e2,f3,none⟩, .leaf ([⟨b8,a6,none⟩,⟨f3,g4,none⟩,⟨f8,e7,none⟩,⟨g4,f5,none⟩,⟨d7,d6,none⟩].map f)),
      (f ⟨g4,g2,none⟩, f ⟨f1,g2,none⟩, .leaf ([⟨b8,a6,none⟩,⟨d1,e1,none⟩,⟨f8,a3,none⟩,⟨e1,h4,none⟩,⟨e8,f8,none⟩,⟨h4,d8,none⟩].map f))]),
    (f ⟨h4,e1,none⟩, f ⟨d1,e1,none⟩, .leaf ([⟨f8,a3,none⟩,⟨e1,h4,none⟩,⟨e8,f8,none⟩,⟨h4,d8,none⟩].map f)),
    (f ⟨h4,f2,none⟩, f ⟨e2,f2,none⟩, .fork [
      (f ⟨f8,c5,none⟩, f ⟨f2,e2,none⟩, .leaf ([⟨b8,a6,none⟩,⟨e2,e1,none⟩,⟨a6,b4,none⟩,⟨g1,e2,none⟩,⟨b4,d3,none⟩].map f))])]

/-- In either actual history the opponent can force a non-check by
    the third turn, including against a player seeking only a draw. -/
theorem necessary :
    (LegalLine initialState target.direct ∧ ReachableState (endOf target.direct) ∧
      Compel.Required (endOf target.direct) 2 0) ∧
    (LegalLine initialState target.other ∧ ReachableState (endOf target.other) ∧
      Compel.Required (endOf target.other) 2 0) :=
  ⟨Compel.reached (p := backed id) (by decide +kernel) (by decide +kernel),
   Compel.reached (p := backed move) (by decide +kernel) (by decide +kernel)⟩

set_option pp.width 160 in
/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Rejoin.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms necessary

/-- Even to guarantee a draw, a player cannot rely on checks alone. -/
theorem defense_limit :
    (∀ g, ForcesAtLeastDraw .black g (endOf target.direct) →
      ¬ Allowance.Within .black g (endOf target.direct) 0) ∧
    (∀ g, ForcesAtLeastDraw .white g (endOf target.other) →
      ¬ Allowance.Within .white g (endOf target.other) 0) :=
  ⟨fun _ safe => Compel.defense necessary.1.2.2 (by decide +kernel) safe,
   fun _ safe => Compel.defense necessary.2.2.2 (by decide +kernel) safe⟩

/-- The earlier win bound follows without a deadline on the game. -/
theorem limit :
    (∀ g, ForcesWin .black g (endOf target.direct) →
      ¬ Allowance.Within .black g (endOf target.direct) 0) ∧
    (∀ g, ForcesWin .white g (endOf target.other) →
      ¬ Allowance.Within .white g (endOf target.other) 0) :=
  ⟨fun g win => defense_limit.1 g win.toForcesAtLeastDraw,
   fun g win => defense_limit.2 g win.toForcesAtLeastDraw⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Rejoin.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limit

end SolveChess.Reflect.Split.Develop.Converge.Rejoin
