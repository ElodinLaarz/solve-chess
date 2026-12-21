import SolveChess.Reflect.Allowance
import SolveChess.Reflect.Rejoin

/-! # Force a strategy to stop giving check

A player seeking a draw might claim it or end play automatically before
having to spend a non-check. We check the actual histories and carry a
cooperative path to mate at every leaf to exclude those possibilities.
-/

namespace SolveChess.Reflect.Split.Develop.Compel

open Horizon OpeningCertificate Allowance

/-- Every strategy offering any guarantee has a legal continuation
    spending more than b non-checks within the next 2*n+1 plies. -/
def Required (s : GameState) (n b : Nat) : Prop :=
  Ongoing s ∧ ∀ {c : Color} {g : Strategy c} {P : Outcome → Prop},
    s.position.sideToMove = c → Guarantees c g P s →
      ∃ ms, LegalLine s ms ∧ Permits c g s ms ∧ ms.length ≤ 2*n+1 ∧ b < spent c s.position ms

inductive Plan where
  | leaf (witness : List Move)
  | fork (arms : List (Move × Move × Plan))

variable {s : GameState} {n b : Nat} {p : Plan}

def early (s : GameState) := Reuse.unique s && decide (s.halfMoveClock < 99)

def child (s : GameState) (a d : Move) := stepState (stepState s a) d

/-- A cooperative path need only establish that mate is possible. -/
def witness : Position → List Move → Bool
  | q, [] => Replay.mateB q.sideToMove.opponent q
  | q, m :: ms => okMove q m && witness (applyMove q m) ms

private theorem mate_path {q : Position} {ms : List Move} (ok : witness q ms = true) :
    matePath q ms = true := by
  induction ms generalizing q with
  | nil => exact decide_eq_true (Replay.mateB_iff.mp ok).1
  | cons a ms ih =>
    obtain ⟨leg,tail⟩ := (Bool.and_eq_true _ _).mp ok
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Contact.legal_ok leg), ih tail⟩

def check : Nat → Nat → GameState → Plan → Bool
  | _, b, s, .leaf path =>
    early s && !path.isEmpty && witness s.position path && covered s.position b []
  | 0, _, _, .fork _ => false
  | n+1, b, s, .fork es =>
    early s && !es.isEmpty && covered s.position b (es.map Prod.fst) &&
      es.all fun (a,d,t) =>
        okMove s.position a && okMove (applyMove s.position a) d &&
          check n (b - cost s.position a) (child s a d) t

private theorem few (ok : early s = true) : repetitionCount s < 2 :=
  count_lt (Reuse.once_of_unique ((Bool.and_eq_true _ _).mp ok).1) _

private theorem soon (ok : early s = true) : s.halfMoveClock < 99 :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2

private theorem after (ok : early s = true) (m : Move) :
    repetitionCount (stepState s m) < 3 ∧ (stepState s m).halfMoveClock < 100 := by
  have h := count_lt (Reuse.once_of_unique ((Bool.and_eq_true _ _).mp ok).1)
    (positionKey (applyMove s.position m))
  have t := soon ok
  simp only [repetitionCount, stepState, List.count_cons_self]
  split <;> omega

private theorem choose {c : Color} {g : Strategy c} {P : Outcome → Prop}
    (ok : early s = true) (live : Ongoing s) (turn : s.position.sideToMove = c)
    (game : Guarantees c g P s) :
    ∃ a, g s = .move a ∧ IsLegalMove s.position a := by
  cases game with
  | terminal done => exact (live ⟨_,done⟩).elim
  | oppTurn _ side => exact (Color.self_ne_opponent _ (turn.symm.trans side)).elim
  | ownDrawNow _ _ _ h =>
    have := few ok
    have := soon ok
    unfold CanClaimDrawNow at h
    omega
  | @ownDrawWithMove _ m _ _ _ _ h =>
    have := after ok m
    unfold CanClaimDrawAfter at h
    omega
  | ownMove _ _ picked leg => exact ⟨_, picked, leg⟩

private theorem force (ok : early s = true) (live : Ongoing s)
    (reply : ∀ a, IsLegalMove s.position a → cost s.position a ≤ b →
      ∃ d k, IsLegalMove (applyMove s.position a) d ∧ k < n ∧
        Required (child s a d) k (b - cost s.position a)) : Required s n b := by
  refine ⟨live, ?_⟩
  intro c g P turn game
  obtain ⟨a,pick,leg⟩ := choose ok live turn game
  by_cases paid : cost s.position a ≤ b
  · obtain ⟨d,k,can,lt,next⟩ := reply a leg paid
    have h := after ok a
    have mid : Ongoing (stepState s a) := Ongoing.of_legalMove (m := d) can
      next.1.not_deadPosition (Nat.lt_trans h.1 (by decide)) (Nat.lt_trans h.2 (by decide))
    have line : LegalLine s [a,d] := ⟨⟨live,leg⟩,⟨mid,can⟩,trivial⟩
    have other : (applyMove s.position a).sideToMove ≠ c := by simp [applyMove,turn]
    have plays : Permits c g s [a,d] := ⟨fun _ => pick,fun side => (other side).elim,trivial⟩
    have again : (child s a d).position.sideToMove = c := by simp [child,stepState,applyMove,turn]
    obtain ⟨tail,path,keep,len,used⟩ := next.2 again (restrict game line plays)
    refine ⟨a :: d :: tail,⟨line.1,line.2.1,path⟩,⟨plays.1,plays.2.1,keep⟩,?_,?_⟩
    · simp only [List.length_cons]; omega
    · simp only [spent,turn,if_true,if_neg other,Nat.zero_add]
      change b < cost s.position a + spent c (child s a d).position tail
      omega
  · refine ⟨[a],⟨⟨live,leg⟩,trivial⟩,⟨fun _ => pick,trivial⟩,by simp,?_⟩
    simp [spent,turn,Nat.lt_of_not_ge paid]

private theorem leaf {path : List Move} (pass : check n b s (.leaf path) = true) :
    Required s n b := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] at pass
  obtain ⟨⟨⟨ok,has⟩,pathOk⟩,cover⟩ := pass
  cases path with
  | nil => simp at has
  | cons a tail =>
    obtain ⟨leg,mate⟩ := (Bool.and_eq_true _ _).mp (mate_path pathOk)
    have live : Ongoing s := Ongoing.of_legalMove (m := a) (of_decide_eq_true leg)
      (live_of_path mate) (Nat.lt_trans (few ok) (by decide)) (Nat.lt_trans (soon ok) (by decide))
    apply force ok live
    intro m legal paid
    have h := List.all_eq_true.mp cover m ((mem_fastLegalMoves_iff _ _).mpr legal)
    simp [Nat.not_lt_of_ge paid] at h

theorem sound (pass : check n b s p = true) : Required s n b := by
  induction n generalizing b s p with
  | zero =>
    cases p with
    | leaf path => exact leaf pass
    | fork _ => contradiction
  | succ n ih =>
    cases p with
    | leaf path => exact leaf pass
    | fork es =>
      simp only [check, Bool.and_eq_true] at pass
      obtain ⟨⟨⟨ok,has⟩,cover⟩,all⟩ := pass
      have arms (a d t) (mem : (a,d,t) ∈ es) :
          IsLegalMove s.position a ∧ IsLegalMove (applyMove s.position a) d ∧
          Required (child s a d) n (b - cost s.position a) := by
        have h := List.all_eq_true.mp all _ mem
        simp only [Bool.and_eq_true] at h
        exact ⟨Contact.legal_ok h.1.1,Contact.legal_ok h.1.2,ih h.2⟩
      have live : Ongoing s := by
        obtain ⟨⟨a,d,t⟩,mem⟩ : ∃ e, e ∈ es := by
          cases es with
          | nil => simp at has
          | cons e _ => exact ⟨e,.head _⟩
        obtain ⟨leg,can,next⟩ := arms a d t mem
        have h := after ok a
        have mid : Ongoing (stepState s a) := Ongoing.of_legalMove (m := d) can
          next.1.not_deadPosition (Nat.lt_trans h.1 (by decide)) (Nat.lt_trans h.2 (by decide))
        exact Ongoing.of_legalMove leg mid.not_deadPosition
          (Nat.lt_trans (few ok) (by decide)) (Nat.lt_trans (soon ok) (by decide))
      apply force ok live
      intro a leg paid
      have h := List.all_eq_true.mp cover a ((mem_fastLegalMoves_iff _ _).mpr leg)
      have mem : a ∈ es.map Prod.fst := by simpa [Nat.not_lt_of_ge paid] using h
      obtain ⟨⟨a',d,t⟩,seen,eq⟩ := List.mem_map.mp mem
      change a' = a at eq
      subst a'
      have good := arms a d t seen
      exact ⟨d,n,good.2.1,Nat.lt_succ_self _,good.2.2⟩

/-- The leaves also justify playing all the way to the start of the tree.
    A strategy followed from an earlier state inherits this constraint. -/
theorem reached {ms : List Move} (path : prefixOK initialState ms = true)
    (pass : check n b (endOf ms) p = true) :
    LegalLine initialState ms ∧ ReachableState (endOf ms) ∧ Required (endOf ms) n b := by
  have ok := sound pass
  have start : early (endOf ms) = true := by
    cases p with
    | leaf _ =>
      simp only [check,Bool.and_eq_true] at pass
      exact pass.1.1.1
    | fork _ =>
      cases n with
      | zero => contradiction
      | succ _ =>
        simp only [check,Bool.and_eq_true] at pass
        exact pass.1.1.1
  have live := legal_to_live path (Reuse.once_of_unique ((Bool.and_eq_true _ _).mp start).1)
    ok.1.not_deadPosition
  exact ⟨live, .replay .initial live, ok⟩

theorem defense {c : Color} {g : Strategy c} (ok : Required s n b)
    (turn : s.position.sideToMove = c) (safe : ForcesAtLeastDraw c g s) :
    ¬ Within c g s b := by
  obtain ⟨ms,legal,plays,_,more⟩ := ok.2 turn safe
  exact fun h => Nat.not_le_of_gt more (h ms legal plays)

end SolveChess.Reflect.Split.Develop.Compel
