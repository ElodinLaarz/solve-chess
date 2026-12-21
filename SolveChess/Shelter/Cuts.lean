import SolveChess.Shelter.Join

/-! # Checking requests for the continuation of the opening defense

The first policy hands off to the second at the prescribed depth.
A request table can be generated with any transposition scheme. Check
its keys and clock limits against every path through both policies.
-/

namespace SolveChess.Shelter

open Horizon Bounds Forward OpeningCertificate

variable {c : Color} {s : GameState} {n k : Nat} {requests : Table}

def check (c : Color) (requests : Table) (n : Nat) (s : GameState) : Bool :=
  (paths c start n s).all fun r => lists c (reply c) requests 3 (r.path.foldl stepState s)

private theorem includesPath {ms : List Move} (len : ms.length = n)
    (legal : LegalLine s ms) (keeps : Permits c.opponent (policy c start) s ms) :
    (⟨ms, (ms.foldl stepState s).halfMoveClock⟩ : Row) ∈ paths c start n s := by
  induction ms generalizing n s with
  | nil =>
    cases len
    simp [paths]
  | cons m ms ih =>
    cases len
    obtain ⟨⟨_, leg⟩, tail⟩ := legal
    obtain ⟨move, rest⟩ := keeps
    have mem : m ∈ edges c start s.position := by
      unfold edges
      split
      · exact (mem_fastLegalMoves_iff _ _).mpr leg
      · rename_i side
        exact List.mem_singleton.mpr (Action.move.inj (move (opponent side))).symm
    rw [List.length_cons, paths]
    exact List.mem_flatMap.mpr ⟨m, mem, List.mem_map.mpr ⟨_, ih rfl tail rest, rfl⟩⟩

theorem check_sound (ok : check c requests n s = true) :
    AtCut c start n s (fun t => lists c (reply c) requests 3 t = true) :=
  fun _ len legal keeps _ => List.all_eq_true.mp ok _ (includesPath len legal keeps)

theorem coverage (base : Defenses) (ok : check c requests n s = true)
    (done : answers (base.bound c) requests = true) : Covered c n s (base.bound c) := by
  intro ms len legal keeps live
  exact lists_sound (check_sound ok ms len legal keeps live) (base.respects c) done

/-- A finite extension needs only one more safe reply per request.
    It does not imply the coverage required by the joining theorem. -/
theorem extend {f : Strategy c} (plan : route c n s.position = true)
    (ok : check c requests n s = true) (more : extended c requests = true)
    (limit : k ≤ n + 6) : ¬ ForcesBy c f s k := by
  intro win
  obtain ⟨ms, len, leg, allowed, keeps, live, _⟩ := (earlier plan).continuation win.1
  have h := (later plan ms len leg keeps live).2
  exact excludes_extended (s := ms.foldl stepState s) (k := k - ms.length) (f := f) h
    (check_sound ok ms len leg keeps live) more (by omega) (win.restrictTo leg allowed)

end SolveChess.Shelter
