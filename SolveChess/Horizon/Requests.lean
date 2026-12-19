import SolveChess.Horizon.Minimum
import SolveChess.Horizon.Cuts

/-! # Checking proposed continuation requests

A request can stand for every retained line reaching its key
at the same or a later clock. First try to cover every line.
Only look for a repetition or an offered return when a lookup
fails somewhere below the current move.
-/

namespace SolveChess.Horizon

open OpeningCertificate Bounds Frozen

variable {c : Color} {g : Strategy c.opponent} {n : Nat} {s : GameState}
    {m : Move} {ms : List Move} {requests : Table}

def keepStep (c : Color) (s : GameState) (m : Move) : Bool :=
  !returns s m && (s.position.sideToMove != c || (returnMove (stepState s m)).isNone)

theorem keepStep_iff : keepStep c s m = true ↔ Direct c s [m] := by
  have ret : returnMove (stepState s m) = none ↔
      ∀ d, IsLegalMove (stepState s m).position d →
        positionKey (applyMove (stepState s m).position d) ∉ (stepState s m).history := by
    unfold returnMove
    rw [List.find?_eq_none]
    simp only [mem_fastLegalMoves_iff, returns_iff]
  simp only [keepStep, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, returns_iff, bne_iff_ne, Option.isNone_iff_eq_none, ret]
  change (_ ∧ (_ ∨ _)) ↔ (_ ∧ (_ → _) ∧ True)
  by_cases turn : s.position.sideToMove = c <;> simp [turn, stepState]

def candidates (c : Color) (g : Strategy c.opponent) (s : GameState) : List Move :=
  if s.position.sideToMove = c then fastLegalMoves s.position
  else match g s with
    | .move m => [m]
    | _ => []

def covers (c : Color) (g : Strategy c.opponent) (requests : Table) : Nat → GameState → Bool
  | 0, s => (requests.find? s.position).any fun k => decide (k ≤ s.halfMoveClock)
  | n+1, s => (candidates c g s).all fun m =>
      covers c g requests n (stepState s m) || !keepStep c s m

private theorem lookup (ok : covers c g requests n s = true)
    (len : ms.length = n) (line : LegalLine s ms) (plays : Permits c.opponent g s ms)
    (clean : Direct c s ms) :
    ∃ e ∈ requests.entries, positionKey e.position = positionKey (ms.foldl stepState s).position ∧
      e.bound ≤ (ms.foldl stepState s).halfMoveClock := by
  induction ms generalizing s n with
  | nil =>
    cases len
    rw [List.length_nil, covers, Option.any_eq_true] at ok
    obtain ⟨k, found, le⟩ := ok
    obtain ⟨e, mem, key, eq⟩ := Table.find?_mem found
    exact ⟨e, mem, key, eq.symm ▸ of_decide_eq_true le⟩
  | cons m ms ih =>
    cases len
    have mem : m ∈ candidates c g s := by
      unfold candidates
      split
      · exact (mem_fastLegalMoves_iff _ _).mpr line.1.2
      · rename_i turn
        simp [plays.1 (opponent turn)]
    rw [List.length_cons, covers] at ok
    have good := List.all_eq_true.mp ok m mem
    have keep : keepStep c s m = true := keepStep_iff.mpr ⟨clean.1, clean.2.1, trivial⟩
    rw [keep, Bool.not_true, Bool.or_false] at good
    exact ih good rfl line.2 plays.2 clean.2.2

theorem covers_kept (ok : covers c g requests n initialState = true)
    (h : Kept c g n s) : ∃ e ∈ requests.entries,
      positionKey e.position = positionKey s.position ∧ e.bound ≤ s.halfMoveClock := by
  obtain ⟨_, rfl, line, plays, clean, rfl⟩ := h.path
  exact lookup ok rfl line plays clean

theorem covers_clear (ok : covers c g requests n initialState = true)
    (done : ∀ e ∈ requests.entries, wins noKeys c e.position e.bound ≠ true) :
    Clear c g n := by
  intro s light win
  obtain ⟨e, mem, key, clock⟩ := covers_kept ok light.kept
  rw [← wins_congr key] at win
  exact done _ mem (wins_mono win clock (fun _ free => free))

end SolveChess.Horizon
