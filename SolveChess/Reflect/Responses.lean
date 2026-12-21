import SolveChess.Reflect.FinishFirst
import SolveChess.Reflect.Ranked
import SolveChess.Reflect.Share

/-! # Ask for a defense after the next attack

Two attacks can leave the same defender on move at different clocks.
A single request at the earlier clock is sufficient. The outstanding
requests can also be answered by a checked library.
-/

namespace SolveChess.Reflect.Split.Develop.Responses

open Bounds Frozen Horizon OpeningReplay

variable {exits requests home : Table} {prior d : Defense}

/-- Use local positions of either color. A move onto a checkmate
    for White fails even when a table lists the terminal position. -/
def edge (prior : Defense) (localRows requests : Table) (e : Entry) (m : Move) : Bool :=
  let p := applyMove e.position m
  let k := tick e.position e.bound m
  !Replay.mateB .white p &&
    (Replies.listed requests p k || Replies.listed localRows p k || decide (prior.bound p ≤ k))

/-- A local cycle is allowed only if every attack is answered.
    At a defender row a single checked continuation suffices. -/
def check (prior : Defense) (exits requests : Table) : Bool :=
  exits.entries.toList.all fun e =>
    exits.shows e &&
    (if e.position.sideToMove = .white then
      decide (prior.bound e.position ≤ e.bound) ||
        (fastLegalMoves e.position).all (edge prior exits requests e)
    else
      -- Avoid consulting every external library when a local reply works.
      (fastLegalMoves e.position).any (fun m =>
        Replies.listed exits (applyMove e.position m) (tick e.position e.bound m)) ||
      decide (prior.bound e.position ≤ e.bound) ||
      (fastLegalMoves e.position).any (edge prior exits requests e))

private theorem enough {p : Position} {k : Nat} (done : answers d.bound requests = true)
    (hit : Replies.listed requests p k = true) : d.bound p ≤ k := by
  obtain ⟨n, found, le⟩ := Replies.listed_iff.mp hit
  obtain ⟨e, mem, eq, bound⟩ := Table.find?_mem found
  rw [← d.respects _ _ eq]
  exact Nat.le_trans
    (of_decide_eq_true (List.all_eq_true.mp done e (Array.mem_toList_iff.mpr mem))) (bound ▸ le)

theorem works (ok : check prior exits requests = true) (done : answers d.bound requests = true) :
    exits.checkUpperWith noKeys .white (merge prior d).bound = true := by
  apply List.all_eq_true.mpr
  intro e mem
  obtain ⟨found, hit⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok e mem)
  refine (Bool.and_eq_true _ _).mpr ⟨found, decide_eq_true ?_⟩
  let both := merge prior d
  have get : exits.upper e.position = e.bound := by
    simp [Table.upper, Table.shows_iff.mp found]
  by_cases old : both.bound e.position ≤ e.bound
  · refine upperOK_mono (hi := both.bound) ?_ (fun _ => Nat.min_le_right _ _) (both.valid _)
    rw [Table.upperWith, get]
    exact Nat.min_eq_right old
  have same : exits.upperWith both.bound e.position = e.bound := by
    simp [Table.upperWith, get, Nat.min_eq_left (Nat.le_of_not_ge old)]
  have fresh : ¬prior.bound e.position ≤ e.bound :=
    fun h => old (Nat.le_trans (merge_left prior d _) h)
  have stop (m : Move) (pass : edge prior exits requests e m = true) :
      Stops noKeys .white (exits.upperWith both.bound) e.position m := by
    simp only [edge, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      Replay.mateB_iff, Bool.or_eq_true, decide_eq_true_eq] at pass
    have le : exits.upperWith both.bound (applyMove e.position m) ≤ tick e.position e.bound m := by
      rcases pass.2 with (req | back) | base
      · exact Nat.le_trans (Nat.min_le_right _ _)
          (Nat.le_trans (merge_right prior d _) (enough done req))
      · obtain ⟨_, found, clock⟩ := Replies.listed_iff.mp back
        apply Nat.le_trans (Nat.min_le_left _ _)
        simpa [Table.upper, found] using clock
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (merge_left prior d _) base)
    refine ⟨.inr ?_, pass.1⟩
    rw [same]
    unfold tick at le
    split at le <;> rename_i reset
    · rw [if_pos reset]
      exact Nat.eq_zero_of_le_zero le
    rw [if_neg reset]
    exact .inr le
  refine .inr (.inr (.inr (.inr ?_)))
  split at hit <;> rename_i side
  · rw [if_pos side]
    rw [decide_eq_false fresh, Bool.false_or] at hit
    exact fun m leg => stop m (List.all_eq_true.mp hit m ((mem_fastLegalMoves_iff _ _).mpr leg))
  rw [if_neg side]
  rw [decide_eq_false fresh, Bool.or_false] at hit
  rcases (Bool.or_eq_true _ _).mp hit with back | via
  · obtain ⟨m, mem, found⟩ := List.any_eq_true.mp back
    refine ⟨m, (mem_fastLegalMoves_iff _ _).mp mem, stop m ?_⟩
    have safe : ¬Mate .white (applyMove e.position m) := by
      intro h
      exact side (by simpa [applyMove] using h.2)
    simp only [edge, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      Replay.mateB_iff, Bool.or_eq_true]
    exact ⟨safe, .inl (.inr found)⟩
  obtain ⟨m, mem, pass⟩ := List.any_eq_true.mp via
  exact ⟨m, (mem_fastLegalMoves_iff _ _).mp mem, stop m pass⟩

def bound (exits : Table) (prior next : Upper) : Upper :=
  exits.upperWith (preferZero prior next)

def extend (prior d : Defense) (ok : check prior exits requests = true)
    (done : answers d.bound requests = true) : Defense where
  bound := bound exits prior.bound d.bound
  respects := Table.upperWith_respects (merge prior d).respects
  valid := Table.upper_ok_with (merge prior d).valid (merge prior d).respects (works ok done)

theorem restores (ok : check prior exits requests = true) (done : answers d.bound requests = true) :
    answers (extend prior d ok done).bound exits = true := by
  apply List.all_eq_true.mpr
  intro e mem
  apply decide_eq_true
  exact Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_of_eq (Table.upper_entry_with (works ok done) (Array.mem_toList_iff.mp mem)))

def finish {f : Fin 8} {idx : Share.Index} (start : roots f home = true)
    (book : Share.check home exits idx = true)
    (prior d : Defense) (ok : check prior exits requests = true)
    (done : answers d.bound requests = true) : WeakSolution :=
  let result := Share.extend (extend prior d ok done) book (restores ok done)
  Split.finish (hi := Share.bound home (bound exits prior.bound d.bound))
    result.respects result.valid (roots_covered _ start)

/-- Close the book and its return moves simultaneously. The remaining
    requests can be at any depth. Their clocks still have to be met. -/
def close {f : Fin 8} (start : roots f exits = true) (prior d : Defense)
    (ok : check prior exits requests = true) (done : answers d.bound requests = true) :
    WeakSolution := by
  let result := extend prior d ok done
  apply Split.finish (hi := bound exits prior.bound d.bound) result.respects result.valid (f := f)
  intro m leg
  exact Nat.eq_zero_of_le_zero (enough (restores ok done)
    (List.all_eq_true.mp start m ((mem_fastLegalMoves_iff _ _).mpr leg)))

/-- Keep an obligation or play one legal defender move and ask for a
    defense at its destination. The new table can contain both turns.
    Several sources may choose the same destination at different clocks. -/
def redirect (requests next : Table) (choose : Position → Option Move) : Bool :=
  requests.entries.toList.all fun e =>
    match choose e.position with
    | none => Replies.listed next e.position e.bound
    | some m => e.position.sideToMove == .black && okMove e.position m &&
        Replies.listed next (applyMove e.position m) (tick e.position e.bound m)

/-- A one-ply minimization can recover a reply at play time. -/
def backup (d : Defense) : Defense where
  bound := Replies.extend .white (.ofList []) d.bound
  respects := Replies.respects _ _ d.respects
  valid := Replies.valid_of_replies d.respects d.valid (by simp [Table.ofList])

variable {next : Table} {choose : Position → Option Move}

theorem recover (ok : redirect requests next choose = true)
    (done : answers d.bound next = true) : answers (backup d).bound requests = true := by
  apply List.all_eq_true.mpr
  intro e mem
  apply decide_eq_true
  have row := List.all_eq_true.mp ok e mem
  simp only [backup, Replies.extend]
  split at row
  · have le := enough done row
    split <;> exact Nat.le_trans (Nat.min_le_right _ _) le
  · rename_i m _
    simp only [Bool.and_eq_true, beq_iff_eq] at row
    rw [if_neg (by simp [row.1.1])]
    apply Nat.le_trans (Nat.min_le_left _ _)
    apply Replies.needed_le.mpr
    exact .inr ⟨m, Contact.legal_ok row.1.2, Replies.cost_le
      (Nat.le_trans (Nat.min_le_right _ _) (enough done row.2))⟩

/-- A reduction supplies a full-game bound on the source table from a
    full-game bound on the target table. It may change the strategy. -/
structure Reduction (src dst : Table) where
  transform : Upper → Upper
  sound : ∀ d : Defense, answers d.bound dst = true →
    Respects (transform d.bound) ∧
    (∀ p, UpperOK noKeys .white (transform d.bound) p) ∧
    answers (transform d.bound) src = true

def Reduction.apply {src dst : Table} (r : Reduction src dst) (d : Defense)
    (done : answers d.bound dst = true) : Defense :=
  ⟨r.transform d.bound, (r.sound d done).1, (r.sound d done).2.1⟩

def compose {a b c : Table} (first : Reduction a b) (second : Reduction b c) :
    Reduction a c where
  transform := first.transform ∘ second.transform
  sound d done := first.sound (second.apply d done) (second.sound d done).2.2

def redirectTo (ok : redirect requests next choose = true) : Reduction requests next where
  transform := Replies.extend .white (.ofList [])
  sound d done := ⟨(backup d).respects, (backup d).valid, recover ok done⟩

/-- A borrowed answer must come from an independently retained row.
    A helper may use another helper, including a return to the source,
    provided the simultaneous local check passes. -/
def relay (prior : Defense) (src rows grants dst : Table) (index : Share.Index) : Bool :=
  (grants.entries.toList.all fun e =>
    Replies.listed dst e.position e.bound || Share.shared dst index e.position e.bound) &&
  check prior rows grants &&
  (src.entries.toList.all fun e =>
    Replies.listed rows e.position e.bound || Replies.listed grants e.position e.bound)

def relayTo {rows grants : Table} {index : Share.Index}
    (ok : relay prior requests rows grants next index = true) : Reduction requests next := by
  refine ⟨bound rows prior.bound, ?_⟩
  intro d done
  simp only [relay, Bool.and_eq_true] at ok
  have paid : answers d.bound grants = true := by
    apply List.all_eq_true.mpr
    intro e mem
    apply decide_eq_true
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp ok.1.1 e mem) with hit | via
    · exact enough done hit
    exact (Share.inherited d.valid d.respects done via).1
  let ext := extend prior d ok.1.2 paid
  refine ⟨ext.respects, ext.valid, List.all_eq_true.mpr ?_⟩
  intro e mem
  apply decide_eq_true
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp ok.2 e mem) with hit | via
  · exact enough (restores ok.1.2 paid) hit
  exact Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_trans (merge_right prior d _) (enough paid via))

def closeAfter {f : Fin 8} (start : roots f exits = true) (prior d : Defense)
    (book : check prior exits requests = true)
    (reduce : Reduction requests next)
    (done : answers d.bound next = true) : WeakSolution :=
  let v := reduce.apply d done
  let paid := (reduce.sound d done).2.2
  let result := extend prior v book paid
  Split.finish (hi := bound exits prior.bound (reduce.transform d.bound))
    result.respects result.valid (f := f) fun m leg =>
      Nat.eq_zero_of_le_zero (enough (restores (d := v) book paid)
        (List.all_eq_true.mp start m ((mem_fastLegalMoves_iff _ _).mpr leg)))

open OpeningCertificate

/-- Append one move to a previously checked history. -/
private theorem append {s : GameState} {ms : List Move} {m : Move}
    (path : prefixOK s ms = true) (early : (ms.foldl stepState s).halfMoveClock < 150)
    (legal : okMove (ms.foldl stepState s).position m = true) :
    prefixOK s (ms ++ [m]) = true := by
  induction ms generalizing s with
  | nil =>
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true early, decide_eq_true (Contact.legal_ok legal)⟩, rfl⟩
  | cons a ms ih =>
    simp only [prefixOK, Bool.and_eq_true] at path
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr path.1,
      ih path.2 early legal⟩

/-- Reuse both prefixes when many fifth attacks have the same parent. -/
def nextPair (s t : GameState) (m : Move) (e : Entry) : Bool :=
  let a := stepState s m
  let b := stepState t (move m)
  decide (s.halfMoveClock < 150) && okMove s.position m &&
    once a && a.halfMoveClock == e.bound &&
    sameKey (positionKey a.position) (positionKey e.position) &&
    decide (t.halfMoveClock < 150) && okMove t.position (move m) &&
    once b && b.halfMoveClock == e.bound &&
    sameKey (positionKey (pos b.position)) (positionKey e.position)

theorem paired {f : Fin 8} {a m : Move} {ms : List Move} {e child : Entry}
    (before : pairOK f e a ms = true)
    (step : nextPair (endOf (directLine f a ms)) (endOf (splitLine f a ms)) m child = true) :
    pairOK f child a (ms ++ [m]) = true := by
  simp only [pairOK, Bool.and_eq_true] at before
  simp only [nextPair, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨early, leg⟩, one⟩, clock⟩, same⟩, early'⟩, leg'⟩, one'⟩, clock'⟩, same'⟩ := step
  have direct : directLine f a (ms ++ [m]) = directLine f a ms ++ [m] := by
    simp [directLine]
  have reflected : splitLine f a (ms ++ [m]) = splitLine f a ms ++ [move m] := by
    simp [splitLine]
  simp only [pairOK, direct, reflected, endOf, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Bool.and_eq_true]
  obtain ⟨⟨⟨⟨⟨⟨⟨pa, _⟩, _⟩, _⟩, pb⟩, _⟩, _⟩, _⟩ := before
  exact ⟨⟨⟨⟨⟨⟨⟨append pa early leg, one⟩, clock⟩, same⟩,
    append pb early' leg'⟩, one'⟩, clock'⟩, same'⟩

/-- Allow an independent defense for some requests and a strategy on
    either history for each remaining request. The chosen color can vary
    from row to row. The existential proof uses the exact reference cutoff.
    It establishes the value only and supplies no executable player. -/
theorem closePairs {f : Fin 8} (start : roots f exits = true) (prior d : Defense)
    (ok : check prior exits requests = true)
    (safe : ∀ x ∈ requests.entries, x.bound < d.bound x.position →
      ∃ a ms, pairOK f x a ms = true ∧
        ((∃ g, ForcesAtLeastDraw .black g (endOf (directLine f a ms))) ∨
         (∃ g, ForcesAtLeastDraw .white g (endOf (splitLine f a ms))))) : HasValue initialState .draw := by
  let reference : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
  refine (close start prior (merge d reference) ok ?_).hasValue
  apply List.all_eq_true.mpr
  intro x mem
  apply decide_eq_true
  by_cases hit : d.bound x.position ≤ x.bound
  · exact Nat.le_trans (merge_left d reference _) hit
  apply Nat.le_trans (merge_right d reference _)
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨a, ms, paths, hold⟩ := safe x (Array.mem_toList_iff.mp mem) (Nat.lt_of_not_ge hit)
  have early := Nat.lt_of_lt_of_le lt (cutoff_le .white x.position)
  obtain ⟨_, directWin, _, splitWin⟩ := pair_wins paths ((cutoff_iff early).mpr lt)
  rcases hold with ⟨_, defense⟩ | ⟨_, defense⟩
  · exact cannot_win (c := .white) defense (Frozen.test_iff.mpr directWin)
  · exact cannot_win (c := .black) defense (Frozen.test_iff.mpr splitWin)

/-- Even if the graph contains cycles, a decisive opening would require
    an attacker win on both actual histories of one remaining request. -/
theorem decisive {f : Fin 8} (start : roots f exits = true)
    (ok : check prior exits requests = true)
    (paired : ∀ x ∈ requests.entries, ∃ a ms, pairOK f x a ms = true)
    (out : ¬ HasValue initialState .draw) :
    ∃ x ∈ requests.entries, ∃ a ms, pairOK f x a ms = true ∧
      ReachableState (endOf (directLine f a ms)) ∧
      HasValue (endOf (directLine f a ms)) .whiteWins ∧
      ReachableState (endOf (splitLine f a ms)) ∧
      HasValue (endOf (splitLine f a ms)) .blackWins := by
  apply Classical.byContradiction
  intro none
  let exactBound : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
  apply out
  refine (close start prior exactBound ok ?_).hasValue
  apply List.all_eq_true.mpr
  intro x mem
  apply decide_eq_true
  apply Nat.le_of_not_gt
  intro lt
  have early := Nat.lt_of_lt_of_le lt (cutoff_le .white x.position)
  obtain ⟨a, ms, paths⟩ := paired x (Array.mem_toList_iff.mp mem)
  exact none ⟨x, Array.mem_toList_iff.mp mem, a, ms, paths, pair_wins paths ((cutoff_iff early).mpr lt)⟩

/-- After coalescing defender replies, a decisive opening still needs
    a winning attack in both histories of one retained or new request. -/
theorem decisiveAfter {f : Fin 8} (start : roots f exits = true)
    (book : check prior exits requests = true)
    (reduce : Reduction requests next)
    (paired : ∀ x ∈ next.entries, ∃ a ms, pairOK f x a ms = true)
    (out : ¬ HasValue initialState .draw) :
    ∃ x ∈ next.entries, ∃ a ms, pairOK f x a ms = true ∧
      ReachableState (endOf (directLine f a ms)) ∧
      HasValue (endOf (directLine f a ms)) .whiteWins ∧
      ReachableState (endOf (splitLine f a ms)) ∧
      HasValue (endOf (splitLine f a ms)) .blackWins := by
  apply Classical.byContradiction
  intro none
  let exactBound : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
  apply out
  refine (closeAfter start prior exactBound book reduce ?_).hasValue
  apply List.all_eq_true.mpr
  intro x mem
  apply decide_eq_true
  apply Nat.le_of_not_gt
  intro lt
  have early := Nat.lt_of_lt_of_le lt (cutoff_le .white x.position)
  obtain ⟨a, ms, paths⟩ := paired x (Array.mem_toList_iff.mp mem)
  exact none ⟨x, Array.mem_toList_iff.mp mem, a, ms, paths, pair_wins paths ((cutoff_iff early).mpr lt)⟩

/-- Both players start before the checking move. The ranked player
    then follows a strictly improving label to mate. -/
theorem win {x : Finish.Case} (ok : x.check = true) :
    Finish.Guard.Starts x.direct .black (Finish.Ranked.black [x]) (2*x.depth) ∧
    Finish.Guard.Starts x.split .white (Finish.Ranked.white [x]) (2*x.depth) := by
  have all : [x].all Finish.Case.check = true := by simp [ok]
  have both := Finish.Ranked.both all (List.mem_singleton_self x)
  exact Finish.Guard.enterChecked ok both.1.2 both.2.2

end SolveChess.Reflect.Split.Develop.Responses
