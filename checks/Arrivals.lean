import SolveChess.Reflect.Compel
import SolveChess.Reflect.MoveIO
import SolveChess.Reflect.EntryClock

/-! Reach the same two keys again at clock 98 in both opening orders.
    A path to mate witnesses that the game is still live. -/

open SolveChess SolveChess.Horizon SolveChess.OpeningCertificate SolveChess.Bounds
open SolveChess.Reflect SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private def late (ms : List Move) (a : Move) (path : List Move) : Bool :=
  let s := endOf ms
  Queen.legalFast initialState ms && Reuse.unique {s with history := s.history.tail} &&
    repetitionCount s == 2 && s.halfMoveClock == 98 && Compel.witness s.position (a :: path)

private theorem reached {ms path : List Move} {a : Move} (ok : late ms a path = true) :
    ReachableState (endOf ms) ∧ Ongoing (endOf ms) ∧
    repetitionCount (endOf ms) = 2 ∧ (endOf ms).halfMoveClock = 98 := by
  simp only [late, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨line, old⟩, twice⟩, clock⟩, mate⟩ := ok
  have few (k : PositionKey) : (endOf ms).history.count k < 5 := by
    have h : (endOf ms).history.tail.count k < 2 := count_lt (Reuse.once_of_unique old) k
    cases e : (endOf ms).history with
    | nil => simp
    | cons x xs =>
      simp only [e, List.tail_cons] at h
      rw [List.count_cons]
      split <;> omega
  have live := live_of_path (Compel.mate_path mate)
  have legal := legal_before_five (Queen.fast_prefix line) few live
  obtain ⟨first, rest⟩ := (Bool.and_eq_true _ _).mp mate
  have ongoing : Ongoing (endOf ms) := Ongoing.of_legalMove (Contact.legal_ok first)
    (live_of_path (Compel.mate_path rest)) (by omega) (by omega)
  exact ⟨.replay .initial legal, ongoing, twice, clock⟩

private def verify (start tour win : List Move) (reset : Bool) : Bool :=
  let ms := start ++ tour
  let s := endOf ms
  match win with
  | [] => false
  | a :: path =>
    late ms a path && sameKey (positionKey s.position) (positionKey (endOf start).position) &&
    if reset then Finish.EntryClock.resets (ms ++ [a])
    else Finish.EntryClock.claimable (ms ++ [a])

def main (args : List String) : IO Unit := do
  let [roots, paths] := args | throw (IO.userError "Expected roots and mate witnesses")
  let starts ← IO.FS.lines roots
  let mates ← IO.FS.lines paths
  let tours ← IO.FS.lines "checks/arrivals.txt"
  unless mates.size == 2 && tours.size == 2 do throw (IO.userError "Expected two tours")
  for row in tours, witness in mates, i in [0,3] do
    let tag :: loop := row.splitOn " " | throw (IO.userError "Missing tour")
    let ["0",start] := starts[i]!.splitOn "\t" | throw (IO.userError "Wrong initial clock")
    let "line" :: path := witness.splitOn " " | throw (IO.userError "Expected mate")
    let a :: jumpMove :: tail ← (start.splitOn " ").mapM CheckIO.readMove |
      throw (IO.userError "Short opening")
    let ms ← loop.mapM CheckIO.readMove
    let win ← path.mapM CheckIO.readMove
    unless tag.toNat? == some i && jumpMove == jump 4 && ms.length == 98 &&
        verify (directLine 4 a tail) ms win (i == 0) &&
        verify (splitLine 4 a tail) (ms.map move) (win.map move) (i == 0) do
      throw (IO.userError s!"Invalid return at {i}")
  IO.println "Reached both keys twice at clock 98 in both opening orders"
