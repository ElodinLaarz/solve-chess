import SolveChess.Horizon.Cuts

/-! # Extending a checked defense by another pair of plies

The next reply may depend on the position reached. A successful
bounded extension still leaves the result of the game open.
-/

namespace SolveChess.Horizon

open Bounds OpeningCertificate

variable {c : Color} {s : GameState} {n k : Nat} {f : Strategy c}
    {p q : Position} {m : Move} {requests : Table} {d : Position → Move}

theorem ForcesBy.restrictTo {ms : List Move} (win : ForcesBy c f s k)
    (path : LegalLine s ms) (allowed : Permits c f s ms) :
    ForcesBy c f (ms.foldl stepState s) (k - ms.length) := by
  refine ⟨restrict win.1 path allowed, ?_⟩
  intro tail legal keeps live
  have going : Ongoing ((ms ++ tail).foldl stepState s) := by
    rwa [List.foldl_append]
  have lim := win.2 _ (path.append legal) (permitted_append allowed keeps) going
  rw [List.length_append] at lim
  omega

def survives (c : Color) (p : Position) (m : Move) : Bool :=
  let q := applyMove p m
  (fastLegalMoves q).all fun a => noMate c (applyMove q a)

/-- Try the knight first, then use the first legal alternative that
    leaves no mate in one. A failed search supplies no defense. -/
def repair? (c : Color) (p : Position) : Option Move :=
  let moves := fastLegalMoves p
  let knight := shuttle p
  if moves.contains knight && survives c p knight then some knight
  else moves.find? (survives c p)

theorem repair_sound (ok : repair? c p = some m) : IsLegalMove p m ∧ survives c p m = true := by
  unfold repair? at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    obtain ⟨legal, safe⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨(mem_fastLegalMoves_iff _ _).mp (List.contains_iff_mem.mp legal), safe⟩
  · exact ⟨(mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some ok),
      List.find?_some ok⟩

/-- Legal moves and their raw successors agree for equal position keys.
    The representative's proposed reply therefore works on every path. -/
theorem two_more (turn : p.sideToMove = c.opponent) (key : positionKey p = positionKey q)
    (ok : repair? c p = some m) : Holds c (fun _ => m) 2 q := by
  obtain ⟨legal, safe⟩ := repair_sound ok
  have side : q.sideToMove = c.opponent := (congrArg PositionKey.sideToMove key).symm.trans turn
  have ne : q.sideToMove ≠ c := by simp [side]
  have next : (applyMove p m).sideToMove = c := by simp [applyMove, turn]
  rw [Holds, if_neg ne]
  refine ⟨(isLegalMove_iff_of_positionKey_eq key m).mp legal, ?_⟩
  rw [← applyMove_eq_of_positionKey_eq key, Holds, if_pos next]
  intro a ha
  exact noMate_sound (List.all_eq_true.mp safe a ((mem_fastLegalMoves_iff _ _).mpr ha))

def extended (c : Color) (requests : Table) : Bool :=
  requests.entries.toList.all fun e =>
    e.position.sideToMove == c.opponent && (repair? c e.position).isSome

theorem excludes_extended (h : Holds c d n s.position)
    (checked : lists c d requests n s = true)
    (survive : extended c requests = true) (le : k ≤ n + 3) :
    ¬ ForcesBy c f s k := by
  intro win
  obtain ⟨ms, len, path, allowed, follows, live, _⟩ := h.continuation win.1
  obtain ⟨e, mem, key, _⟩ := listed checked ms len path follows live
  have good := List.all_eq_true.mp survive e (Array.mem_toList_iff.mpr mem)
  obtain ⟨turn, someMove⟩ := (Bool.and_eq_true _ _).mp good
  have side := beq_iff_eq.mp turn
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp someMove
  have second := two_more side key hm
  have side' : (ms.foldl stepState s).position.sideToMove = c.opponent :=
    (congrArg PositionKey.sideToMove key).symm.trans side
  exact second.excludes_next (s := ms.foldl stepState s) (k := k - ms.length) (f := f)
    (by simp [turnAfter, side']) (by omega) (win.restrictTo path allowed)

end SolveChess.Horizon
