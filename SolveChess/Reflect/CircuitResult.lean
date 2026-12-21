import SolveChess.Reflect.CircuitData
import SolveChess.Reflect.CircuitSound
import SolveChess.Reflect.Joint

/-! # Play the checking defenses and combine them with the opening library -/

namespace SolveChess.Reflect.Split.Develop

open Bounds Horizon Frozen OpeningCertificate

namespace Circuit

variable {xs : List Plan}

def library (pass : xs.all Plan.check = true) : OpeningReplay.Defense :=
  OpeningReplay.indexed _ (closed pass)

/-- Store the same keys as the certified library. The player only
    needs the index, so no proof of closure enters its definition. -/
def keysFor (xs : List Plan) : Std.HashSet Nat :=
  .ofList ((collect xs).map Replay.code)

def fromKeys (keys : Std.HashSet Nat) (c : Color) : Strategy c.opponent :=
  resume c (fun p => if OpeningReplay.marked keys (view c p) then 0 else 150)

def player (_pass : xs.all Plan.check = true) := fromKeys (keysFor xs)

/-- Any history and clock work, including positions inside the trees. -/
theorem safe (pass : xs.all Plan.check = true) {c : Color} {s : GameState} (side : s.position.sideToMove = c)
    (hit : Finish.known (collect xs) (view c s.position) = true) :
    ForcesAtLeastDraw c.opponent (player pass c) s := by
  have ok : ∀ p, UpperOK noKeys c ((library pass).bound ∘ view c) p := by
    cases c with
    | white => exact (library pass).valid
    | black => exact Reflect.upper (library pass).valid
  have turn : (view c s.position).sideToMove = .white := by
    cases c <;> simp [view, pos, side, Color.opponent]
  have enough : ((library pass).bound ∘ view c) s.position ≤ s.halfMoveClock := by
    rw [library, OpeningReplay.indexed_eq]
    simp [Finish.upper, Finish.covered, turn, hit]
  have nm : ¬ Mate c s.position := by
    intro mate
    exact Color.opponent_ne_self _ (side ▸ mate.2)
  have eq : player pass c = Bounds.defend noKeys c ((library pass).bound ∘ view c) (claimLimit s) := by
    change resume c ((library pass).bound ∘ view c) = _
    funext t
    simp [resume, Bounds.defend, Request, noKeys]
  rw [eq]
  exact Bounds.defend_safe ok (fun _ h => by contradiction) enough nm

def defense := library passed

-- A closed index is shared by every candidate move in every replay.
-- Partially applying player to passed rebuilt it inside each lookup.
private def planKeys := keysFor plans
def play := fromKeys planKeys

theorem play_eq : play = player passed := rfl

theorem holds {c : Color} {s : GameState} (side : s.position.sideToMove = c)
    (hit : Finish.known (collect plans) (view c s.position) = true) :
    ForcesAtLeastDraw c.opponent (play c) s :=
  safe passed side hit

/-- At a checked history the final move is itself a certified choice. -/
def Starts (ms : List Move) (c : Color) (f : Strategy c) : Prop :=
  ReachableState (endOf ms.dropLast) ∧
    ForcesAtLeastDraw c (Finish.Guard.enter ms f) (endOf ms.dropLast)

open Finish.Guard in
private theorem earlier {ms : List Move} {c : Color} {f : Strategy c}
    (ne : ms ≠ []) (line : LegalLine initialState ms)
    (turn : (endOf ms).position.sideToMove = c.opponent)
    (safe : ForcesAtLeastDraw c f (endOf ms)) : Starts ms c f := by
  suffices ∀ (ds : List Move) (m : Move), ms = ds ++ [m] → Starts ms c f from
    this ms.dropLast (ms.getLast ne) (List.dropLast_concat_getLast ne).symm
  intro ds m eq
  subst ms
  obtain ⟨path, legal⟩ := lastLegal line
  have after : endOf (ds ++ [m]) = stepState (endOf ds) m := by simp [endOf]
  rw [after] at safe turn
  have side : (endOf ds).position.sideToMove = c := by
    simpa [stepState, applyMove] using congrArg Color.opponent turn
  simp only [Starts, enter, List.getLast?_concat, List.dropLast_concat]
  refine ⟨.replay .initial path, .ownMove legal.1 side (if_pos rfl) legal.2 ?_⟩
  apply keepLaterActions safe
  intro t h
  simp only [stepState, List.length_cons] at h
  exact (if_neg (by omega : t.history.length ≠ (endOf ds).history.length)).symm

private theorem lines (pass : xs.all Plan.check = true) {x : Plan} (mem : x ∈ xs) :
    (LegalLine initialState x.direct ∧ (endOf x.direct).position.sideToMove = .white ∧
      ForcesAtLeastDraw .black (player pass .white) (endOf x.direct)) ∧
    (LegalLine initialState x.split ∧ (endOf x.split).position.sideToMove = .black ∧
      ForcesAtLeastDraw .white (player pass .black) (endOf x.split)) := by
  have ok := List.all_eq_true.mp pass x mem
  simp only [Plan.check, Plan.paths, Bool.and_eq_true, beq_iff_eq, sameKey_iff, route_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,sa⟩,sb⟩,_⟩,eq⟩,side⟩,_⟩,wa⟩,wb⟩,_⟩ := ok
  have flipped : (endOf x.split).position.sideToMove = .black := by
    have h : (endOf x.split).position.sideToMove.opponent = .white :=
      (congrArg PositionKey.sideToMove eq).trans side
    simpa using congrArg Color.opponent h
  have found : x.position ∈ collect xs :=
    List.mem_flatMap.mpr ⟨x, mem, root _ _ _⟩
  exact ⟨⟨legal_to_live (Queen.fast_prefix a) sa (live_of_path wa), side,
      safe pass side (Finish.known_iff.mpr ⟨_, found, rfl⟩)⟩,
    ⟨legal_to_live (Queen.fast_prefix b) sb (live_of_path wb), flipped,
      safe pass flipped (Finish.known_iff.mpr ⟨_, found, eq.symm⟩)⟩⟩

theorem both {x : Plan} (mem : x ∈ plans) :
    (ReachableState (endOf x.direct) ∧ ForcesAtLeastDraw .black (play .white) (endOf x.direct)) ∧
    (ReachableState (endOf x.split) ∧ ForcesAtLeastDraw .white (play .black) (endOf x.split)) := by
  obtain ⟨⟨a, _, sa⟩, ⟨b, _, sb⟩⟩ := lines passed mem
  exact ⟨⟨.replay .initial a, sa⟩, ⟨.replay .initial b, sb⟩⟩

theorem enter (pass : xs.all Plan.check = true) {x : Plan} (mem : x ∈ xs) :
    Starts x.direct .black (player pass .white) ∧ Starts x.split .white (player pass .black) := by
  obtain ⟨⟨a, turn, sa⟩, ⟨b, flipped, sb⟩⟩ := lines pass mem
  exact ⟨earlier (by simp [Plan.direct, directLine, before]) a turn sa,
    earlier (by simp [Plan.split, splitLine, after]) b flipped sb⟩

theorem enterBoth {x : Plan} (mem : x ∈ plans) :
    Starts x.direct .black (play .white) ∧ Starts x.split .white (play .black) :=
  enter passed mem

end Circuit

namespace OpeningReplay

def withCircuits := merge joint Circuit.defense

theorem circuit_subset (book : Book) {e : Entry} (mem : e ∈ scan withCircuits book) :
    e ∈ scan joint book :=
  (merge_sub joint _ book mem).1

/-- Check each remaining exit at its requested clock against the merged
    defense. An accepted row is available to all subsequent rows. -/
def tryRow (base : Defense) (e : Entry) : Defense :=
  let row := Replay.Tree.node .leaf (Replay.code e.position) e.bound .leaf
  if ok : passes base row then extend base row ok else base

def expanded (book : Book) : Defense :=
  (scan withCircuits book).foldl tryRow withCircuits

theorem tryRow_le (base : Defense) (e : Entry) (p : Position) :
    (tryRow base e).bound p ≤ base.bound p := by
  unfold tryRow
  dsimp only
  split
  · exact improves _ _ _ _
  · exact Nat.le_refl _

theorem expanded_subset (book : Book) {e : Entry} (mem : e ∈ scan (expanded book) book) :
    e ∈ scan withCircuits book := by
  suffices ∀ (xs : List Entry) (d : Defense), (xs.foldl tryRow d).bound e.position ≤
      d.bound e.position by
    simp only [scan, scanBound, List.mem_filter, decide_eq_true_eq] at mem ⊢
    exact ⟨mem.1, Nat.lt_of_lt_of_le mem.2 (this (scan withCircuits book) withCircuits)⟩
  intro xs
  induction xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons x xs ih =>
    intro d
    rw [List.foldl_cons]
    have h := ih (tryRow d x)
    exact Nat.le_trans h (tryRow_le d x e.position)

def tryBound (hi : Upper) (e : Entry) : Upper :=
  let row := Replay.Tree.node .leaf (Replay.code e.position) e.bound .leaf
  if row.all (Replay.Tree.upperEntry .white hi row) then row.upper hi else hi

def circuitBound : Upper :=
  preferZero jointBound (indexBound (indexKeys (Circuit.collect Circuit.plans)))

theorem circuitBound_eq : withCircuits.bound = circuitBound := by
  simp only [withCircuits, circuitBound, merge, jointBound_eq, Circuit.defense, Circuit.library, indexed]

def expandedBound (book : Book) : Upper :=
  (scanBound circuitBound book).foldl tryBound circuitBound

theorem expanded_eq (book : Book) : (expanded book).bound = expandedBound book := by
  suffices ∀ (xs : List Entry) (d : Defense),
      (xs.foldl tryRow d).bound = xs.foldl tryBound d.bound by
    simp only [expanded, expandedBound, this, scan, circuitBound_eq]
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro d
    rw [List.foldl_cons, List.foldl_cons, ih]
    have same : (tryRow d e).bound = tryBound d.bound e := by
      simp only [tryRow, passes, tryBound]
      split
      · simp only [extend]
      · rfl
    rw [same]

def finishCircuits (book : Book) (checked : Develop.check book = true)
    (done : scan (expanded book) book = []) : WeakSolution :=
  solveWith (expandedBound book) (expanded book) (expanded_eq book) book checked
    ((scan_eq (expanded book) book).symm.trans done)

end OpeningReplay

end SolveChess.Reflect.Split.Develop
