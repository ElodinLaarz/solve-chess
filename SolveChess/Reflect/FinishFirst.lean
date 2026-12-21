import SolveChess.Reflect.GuardResult

/-! # Play the first move of a checked counterattack

A tree records the position *after* the first checking move.
Start one ply earlier by making that move and keeping the same player
on every subsequent turn, even if the move reset the clock.
-/

namespace SolveChess.Reflect.Split.Develop.Finish.Guard

open Horizon OpeningCertificate Bounds

variable {c : Color} {s : GameState} {n : Nat} {m : Move} {f : Strategy c} {ms : List Move}

def lead (s : GameState) (m : Move) (f : Strategy c) : Strategy c := fun t =>
  if t.history.length = s.history.length then .move m else f t

theorem first (turn : s.position.sideToMove = c) (legal : IsLegalAction s (.move m))
    (won : ForcesBy c f (stepState s m) n) :
    ForcesBy c (lead s m f) s (n + 1) := by
  have later (t : GameState) (h : (stepState s m).history.length ≤ t.history.length) :
      lead s m f t = f t := by
    simp only [stepState, List.length_cons] at h
    exact if_neg (by omega)
  have act : lead s m f s = .move m := if_pos rfl
  refine ⟨.ownMove legal.1 turn act legal.2
    (keepLaterActions won.1 fun t h => (later t h).symm), ?_⟩
  rintro (_ | ⟨d, rest⟩) line follows live
  · exact Nat.zero_lt_succ _
  have eq : m = d := Action.move.inj (act.symm.trans (follows.1 turn))
  subst d
  exact Nat.succ_lt_succ (won.2 rest line.2
    (prefix_agrees (fun t h _ => later t h) follows.2) live)

theorem lastLegal (h : LegalLine s (ms ++ [m])) :
    LegalLine s ms ∧ IsLegalAction (ms.foldl stepState s) (.move m) := by
  induction ms generalizing s with
  | nil => exact ⟨trivial, h.1⟩
  | cons a tail ih =>
    obtain ⟨path, legal⟩ := ih h.2
    exact ⟨⟨h.1, path⟩, legal⟩

def enter (ms : List Move) (f : Strategy c) : Strategy c :=
  match ms.getLast? with
  | some m => lead (endOf ms.dropLast) m f
  | none => f

def Starts (ms : List Move) (c : Color) (f : Strategy c) (n : Nat) : Prop :=
  ReachableState (endOf ms.dropLast) ∧
    ForcesBy c (enter ms f) (endOf ms.dropLast) (n + 1)

theorem earlier (ne : ms ≠ []) (line : LegalLine initialState ms)
    (turn : (endOf ms).position.sideToMove = c.opponent)
    (win : ForcesBy c f (endOf ms) n) : Starts ms c f n := by
  suffices ∀ (ds : List Move) (m : Move), ms = ds ++ [m] → Starts ms c f n from
    this ms.dropLast (ms.getLast ne) (List.dropLast_concat_getLast ne).symm
  intro ds m eq
  subst ms
  obtain ⟨path, legal⟩ := lastLegal line
  have after : endOf (ds ++ [m]) = stepState (endOf ds) m := by simp [endOf]
  rw [after] at win turn
  have side : (endOf ds).position.sideToMove = c := by
    have h := congrArg Color.opponent turn
    simpa [stepState, applyMove] using h
  simpa [Starts, enter] using
    (show ReachableState (endOf ds) ∧ ForcesBy c (lead (endOf ds) m f) (endOf ds) (n + 1) from
      ⟨.replay .initial path, first side legal win⟩)

private theorem path (pa : prefixOK initialState ms = true) (single : once (endOf ms) = true)
    (win : ForcesBy c f (endOf ms) n) : LegalLine initialState ms := by
  have yes : Frozen.test (endOf ms) c = true := Frozen.test_iff.mpr ⟨_, win.1⟩
  rw [once_test single] at yes
  exact legal_to_live pa single (Frozen.not_dead yes)

private theorem flipTurn {p q : Position} (side : p.sideToMove = .white)
    (eq : positionKey (pos q) = positionKey p) : q.sideToMove = .black := by
  have h : q.sideToMove.opponent = .white := (congrArg PositionKey.sideToMove eq).trans side
  simpa using congrArg Color.opponent h

/-- Both histories are legal through the move entering the attack. -/
theorem entryFacts {x : Case} {g : Strategy .black} {h : Strategy .white}
    (ok : x.check = true) (win : ForcesBy .black g (endOf x.direct) n)
    (mirror : ForcesBy .white h (endOf x.split) n) :
    LegalLine initialState x.direct ∧ (endOf x.direct).position.sideToMove = .white ∧
    LegalLine initialState x.split ∧ (endOf x.split).position.sideToMove = .black := by
  simp only [Case.check, Case.paths, Bool.and_eq_true, sameKey_iff, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, sa⟩, sb⟩, _⟩, _⟩, eq⟩, turn⟩, _⟩ := ok
  exact ⟨path (Queen.fast_prefix a) sa win, turn, path (Queen.fast_prefix b) sb mirror,
    flipTurn turn eq⟩

/-- Every checked attack gives a playable win before the defender has
    picked a response. The first move counts toward the deadline. -/
theorem enterChecked {x : Case} {g : Strategy .black} {h : Strategy .white}
    (ok : x.check = true) (win : ForcesBy .black g (endOf x.direct) n)
    (mirror : ForcesBy .white h (endOf x.split) n) :
    Starts x.direct .black g n ∧ Starts x.split .white h n := by
  obtain ⟨left, first, right, second⟩ := entryFacts ok win mirror
  exact ⟨earlier (by simp [Case.direct, directLine, before]) left first win,
    earlier (by simp [Case.split, splitLine, after]) right second mirror⟩

theorem attack {x : Case} (mem : x ∈ plans) :
    Starts x.direct .black x.black (2*x.depth) ∧ Starts x.split .white x.white (2*x.depth) :=
  enterChecked (List.all_eq_true.mp passed x mem) (solved mem).1.2 (solved mem).2.2

/-- A replayed continuation also solves the choice one move earlier,
    even if the last move gave mate or reset the clock. -/
theorem enterPair {e : Entry} {a : Move} {tail : List Move}
    (replay : pairOK 4 e a tail = true) (turn : e.position.sideToMove = .white)
    (member : known (collect plans) e.position = true) (early : e.bound < 90) :
    let ds := directLine 4 a tail
    let ts := splitLine 4 a tail
    Starts ds .black (asBlack (endOf ds)) 10 ∧ Starts ts .white (asWhite (endOf ts)) 10 := by
  obtain ⟨⟨_, win⟩, _, mirror⟩ := pair replay member early
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at replay
  obtain ⟨⟨⟨⟨⟨⟨⟨pa, sa⟩, _⟩, ka⟩, pb⟩, sb⟩, _⟩, kb⟩ := replay
  exact ⟨earlier (by simp [directLine, before]) (path pa sa win)
      ((congrArg PositionKey.sideToMove ka).trans turn) win,
    earlier (by simp [splitLine, after]) (path pb sb mirror) (flipTurn turn kb) mirror⟩

end SolveChess.Reflect.Split.Develop.Finish.Guard
