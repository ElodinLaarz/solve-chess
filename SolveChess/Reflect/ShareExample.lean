import SolveChess.Reflect.Share
import SolveChess.Reflect.Circuit

/-! # One exit covers two checks

After the only legal block the attacker has reached the same key
as after one of two possible pawn moves in the independent exit.
The last pawn push can leave a different raw en passant field.
-/

namespace SolveChess.Reflect.Split.Develop.Share.Example

open Bounds Horizon Frozen OpeningCertificate Square

def first : Move := ⟨a2,a3,none⟩
def single : Move := ⟨f2,f3,none⟩
def double : Move := ⟨f2,f4,none⟩
def block : Move := ⟨g2,g3,none⟩
def checkedLine (m : Move) : List Move :=
  [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, m, ⟨f8,b4,none⟩, ⟨c1,b2,none⟩, ⟨d8,h4,none⟩]
def source : List Move :=
  [⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨c1,b2,none⟩, ⟨d8,h4,none⟩, block, ⟨f8,b4,none⟩]
def direct (tail : List Move) := directLine 4 first tail
def reflected (tail : List Move) := splitLine 4 first tail

def branch (m : Move) : Entry := ⟨(endOf (direct (checkedLine m))).position, 2⟩
def original : Entry := ⟨(endOf (direct source)).position, 0⟩
def home : Table := .ofList [branch single, branch double]
def exits : Table := .ofList [original]

def index : Index := fun p =>
  if sameKey (positionKey p) (positionKey (applyMove original.position single))
  then some (0,single) else some (0,double)

set_option maxRecDepth 32000
set_option maxHeartbeats 120000000
set_option Elab.async false

theorem verified : Share.check home exits index = true := by decide +kernel

theorem both (d : OpeningReplay.Defense) (h : d.bound original.position = 0) :
    ∃ result : OpeningReplay.Defense, answers result.bound home = true := by
  have done : answers d.bound exits = true := by
    simpa [answers, exits, Table.ofList, original] using h
  exact ⟨Share.extend d verified done, restore (by decide +kernel) verified d done⟩

/-- A separate route proves that the two histories are live. -/
def witness : List Move := [⟨h4,h2,none⟩, ⟨b1,c3,none⟩, ⟨h2,g3,none⟩]

def compares (xs ys : List Move) (forced : Move) (finish : List Move) : Bool :=
  let a := endOf xs
  let b := endOf ys
  Queen.legalFast initialState xs && once a && a.halfMoveClock == 2 &&
  Queen.legalFast initialState ys && once b && b.halfMoveClock == 0 &&
  fastLegalMoves a.position == [forced] && !decide (OnlyNonAdjacentKings a.position.board) &&
  tick a.position 2 forced == 0 &&
  sameKey (positionKey (applyMove a.position forced)) (positionKey b.position) &&
  Circuit.route a.position (forced :: finish) && Circuit.route b.position finish

def pairs (m : Move) : Bool :=
  compares (direct (checkedLine m)) (direct (source ++ [m])) block witness &&
  compares (reflected (checkedLine m)) (reflected (source ++ [m])) (move block) (witness.map move)

theorem shortOK : pairs single = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

theorem longOK : pairs double = true := by
  apply (Bool.and_eq_true _ _).mpr
  constructor <;> as_aux_lemma => decide +kernel

/-- The value after a forced reset can be read at the common child.
    No optional claim can intervene on these fresh lines. -/
def Equivalent (xs ys : List Move) : Prop :=
  ReachableState (endOf xs) ∧ ReachableState (endOf ys) ∧
  ∀ o, HasValue (endOf xs) o ↔ HasValue (endOf ys) o

private theorem uniqueValue {a b : GameState}
    (same : ∀ c, Frozen.test a c = true ↔ Frozen.test b c = true) :
    ∀ o, HasValue a o ↔ HasValue b o := by
  have w : HasValue a .whiteWins ↔ HasValue b .whiteWins := by
    simpa only [Frozen.test_iff] using same .white
  have k : HasValue a .blackWins ↔ HasValue b .blackWins := by
    simpa only [Frozen.test_iff] using same .black
  intro o
  cases o with
  | whiteWins => exact w
  | blackWins => exact k
  | draw =>
    constructor
    · intro da
      obtain ⟨o, ho, _⟩ := exists_unique_gameValue b
      cases o with
      | whiteWins => cases da.unique (w.mpr ho)
      | blackWins => cases da.unique (k.mpr ho)
      | draw => exact ho
    · intro db
      obtain ⟨o, ho, _⟩ := exists_unique_gameValue a
      cases o with
      | whiteWins => cases db.unique (w.mp ho)
      | blackWins => cases db.unique (k.mp ho)
      | draw => exact ho

theorem equivalent {xs ys : List Move} {forced : Move} {finish : List Move}
    (ok : compares xs ys forced finish = true) : Equivalent xs ys := by
  simp only [compares, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, sameKey_iff, Circuit.route_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨px, sx⟩, cx⟩, py⟩, sy⟩, cy⟩, only⟩, full⟩, reset⟩, eq⟩, wx⟩, wy⟩ := ok
  refine ⟨.replay .initial (legal_to_live (Queen.fast_prefix px) sx (live_of_path wx)),
    .replay .initial (legal_to_live (Queen.fast_prefix py) sy (live_of_path wy)), uniqueValue ?_⟩
  have legal (m : Move) : IsLegalMove (endOf xs).position m ↔ m = forced := by
    simp only [← mem_fastLegalMoves_iff, only, List.mem_singleton]
  have has : HasLegalMove (endOf xs).position := ⟨forced, (legal _).mpr rfl⟩
  intro c
  rw [once_test sx, once_test sy, cx, cy, wins_spec]
  have nm : ¬ Mate c (endOf xs).position := fun h => h.1.2 has
  simp only [nm, false_or, has, full, or_true, show 2 < 100 by decide,
    show 2 < 150 by decide, true_and, legal]
  split <;> simp [Good, reset, noKeys, wins_congr eq]

theorem bothOrders (m : Move) (choice : m = single ∨ m = double) :
    Equivalent (direct (checkedLine m)) (direct (source ++ [m])) ∧
    Equivalent (reflected (checkedLine m)) (reflected (source ++ [m])) := by
  have ok : pairs m = true := choice.elim (fun h => h ▸ shortOK) (fun h => h ▸ longOK)
  obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨equivalent x, equivalent y⟩

end SolveChess.Reflect.Split.Develop.Share.Example
