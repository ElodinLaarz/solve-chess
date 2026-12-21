import SolveChess.Reflect.Block
import SolveChess.Reflect.CircuitSound
import SolveChess.Reflect.Pressure
import SolveChess.Reflect.Responses

/-! # Can the side to move always give check?

There are two finite witnesses. A checking circuit ends each branch in
mate or at an earlier key. An escape tree answers every check and ends
only where no legal check remains. The latter rules out wins by checks
alone, even if the winning strategy has no stated deadline.
-/

namespace SolveChess.Reflect.Split.Develop.CheckRun

open Bounds Horizon OpeningCertificate

variable {p q : Position} {n : Nat} {t : Block.Tree} {c : Color} {s : GameState}
  {g : Strategy c} {xs : List Circuit.Plan}

def stops : Nat → Position → Block.Tree → Bool
  | 0, _, _ => false
  | n+1, p, .fork es =>
    ((fastLegalMoves p).all fun m =>
      let q := applyMove p m
      !Fast.fastInCheck q.board q.sideToMove || es.any fun e => e.1 == m) &&
    es.all fun (m,d,t) =>
      let q := applyMove p m
      okMove q d && stops n (applyMove q d) t

theorem finite (ok : stops n p t = true) : sustain n 0 p ≠ true := by
  induction n generalizing p t with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | fork es =>
      simp only [stops, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, beq_iff_eq] at ok
      intro yes
      obtain ⟨m, leg, low, result⟩ := sustain_next.mp yes
      have hit := ok.1 m ((mem_fastLegalMoves_iff _ _).mpr leg)
      have check : Fast.fastInCheck (applyMove p m).board (applyMove p m).sideToMove = true := by
        unfold cost at low
        split at low <;> first | assumption | omega
      obtain ⟨⟨a,d,u⟩, mem, eq⟩ := hit.resolve_left (by simp [check])
      change a = m at eq
      subst a
      obtain ⟨can, next⟩ := ok.2 _ mem
      have reply := Contact.legal_ok can
      rcases result with mat | ⟨_, all⟩
      · exact mat.2 ⟨d, reply⟩
      exact ih next (by simpa using all d reply)

/-- This applies to either move order, regardless of clock and history.
    The line still has to be won after playing the non-check. -/
theorem necessary (ok : stops n p t = true)
    (eq : positionKey s.position = positionKey p ∨ positionKey s.position = positionKey (pos p))
    (side : s.position.sideToMove = c) (win : ForcesWin c g s) :
    ∃ ms : List Move, LegalLine s ms ∧ Permits c g s ms ∧
      ms.length ≤ 2*n ∧ 0 < breaks s.position ms ∧
      let u := ms.foldl stepState s
      u.position.sideToMove = c ∧ ForcesWin c g u := by
  apply exceed win side
  intro yes
  apply finite ok
  rcases eq with h | h
  · rwa [same h] at yes
  rw [same h] at yes
  simpa using mirror yes

/-- A checked return supplies another check at every horizon. -/
theorem unlimited (ok : xs.all Circuit.Plan.check = true)
    (can : ∃ m, IsLegalMove p m ∧
      let q := applyMove p m
      Fast.fastInCheck q.board q.sideToMove = true ∧ q ∈ Circuit.collect xs)
    (k : Nat) : sustain k 0 p = true := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨m, leg, check, found⟩ := can
    refine sustain_next.mpr ⟨m, leg, by simp [cost, check], ?_⟩
    by_cases moves : HasLegalMove (applyMove p m)
    · refine .inr ⟨moves, fun a legal => ?_⟩
      simpa using ih (Circuit.supports ok _ found a legal)
    exact .inl ⟨Fast.fastInCheck_iff.mp check, moves⟩

def starts (x : Circuit.Plan) : Bool :=
  let p := (endOf x.direct.dropLast).position
  let q := (endOf x.split.dropLast).position
  sameKey (positionKey q) (positionKey (pos p)) &&
    x.direct.getLast?.any fun m => okMove p m &&
      (x.direct.dropLast ++ [m] == x.direct)

/-- At the key before the first check the two outcomes are disjoint.
    The clock-free test allows the attack to continue even past draws. -/
theorem runs {x : Circuit.Plan} (ok : xs.all Circuit.Plan.check = true)
    (mem : x ∈ xs) (entry : starts x = true) (k : Nat) :
    sustain k 0 (endOf x.direct.dropLast).position = true ∧
    sustain k 0 (endOf x.split.dropLast).position = true := by
  simp only [starts, Bool.and_eq_true, sameKey_iff, Option.any_eq_true, beq_iff_eq] at entry
  obtain ⟨eq, d, _, leg, path⟩ := entry
  suffices h : sustain k 0 (endOf x.direct.dropLast).position = true from
    ⟨h, by rw [same eq]; exact mirror h⟩
  refine unlimited ok ⟨d, Contact.legal_ok leg, ?_⟩ k
  have dest : applyMove (endOf x.direct.dropLast).position d = x.position := by
    have step := congrArg (fun ms => (endOf ms).position) path
    simpa [endOf, stepState, Circuit.Plan.position] using step
  simp only [dest]
  have pass := List.all_eq_true.mp ok x mem
  simp only [Circuit.Plan.check, Circuit.Plan.paths, Bool.and_eq_true] at pass
  have turn : x.position.sideToMove = .white := eq_of_beq pass.1.1.1.1.2
  rw [turn]
  exact ⟨pass.1.1.1.2, List.mem_flatMap.mpr ⟨x, mem, Circuit.root _ _ _⟩⟩

def Needs (c : Color) (s : GameState) (n : Nat) : Prop :=
  ∀ g, ForcesWin c g s →
    ∃ ms : List Move, LegalLine s ms ∧ Permits c g s ms ∧
      ms.length ≤ 2*n ∧ 0 < breaks s.position ms ∧
      let u := ms.foldl stepState s
      u.position.sideToMove = c ∧ ForcesWin c g u

/-- The verified win and the need to stop checking start at the same
    history, before choosing the first reply. -/
def Threat (x : Finish.Case) (n : Nat) : Prop :=
  (Finish.Guard.Starts x.direct .black (Finish.Ranked.black [x]) (2*x.depth) ∧
    Finish.Guard.Starts x.split .white (Finish.Ranked.white [x]) (2*x.depth)) ∧
  Needs .black (endOf x.direct.dropLast) n ∧ Needs .white (endOf x.split.dropLast) n

theorem threat {x : Finish.Case} (pass : x.check = true)
    (ok : stops n (endOf x.direct.dropLast).position t = true)
    (pair : ((endOf x.direct.dropLast).position.sideToMove == .black &&
      (endOf x.split.dropLast).position.sideToMove == .white &&
      sameKey (positionKey (endOf x.split.dropLast).position)
        (positionKey (pos (endOf x.direct.dropLast).position))) = true) :
    Threat x n := by
  simp only [Bool.and_eq_true, beq_iff_eq, sameKey_iff] at pair
  exact ⟨Responses.win pass, fun _ => necessary ok (.inl rfl) pair.1.1,
    fun _ => necessary ok (.inr pair.2) pair.1.2⟩

/-! Split large trees into independent kernel reductions. -/
def escapeArm (p : Position) (n : Nat) (e : Move × Move × Block.Tree) :=
  let (m,d,u) := e
  let q := applyMove p m
  okMove q d && stops n (applyMove q d) u

theorem stopFork {es : List (Move × Move × Block.Tree)}
    (cover : ((fastLegalMoves p).all fun m =>
      let q := applyMove p m
      !Fast.fastInCheck q.board q.sideToMove || es.any fun e => e.1 == m) = true)
    (arms : es.all (escapeArm p n) = true) : stops (n+1) p (.fork es) = true :=
  (Bool.and_eq_true _ _).mpr ⟨cover, arms⟩

theorem stopCons {es : List (Move × Move × Block.Tree)} {m d : Move}
    (leg : okMove (applyMove p m) d = true)
    (next : stops n (applyMove (applyMove p m) d) t = true)
    (rest : es.all (escapeArm p n) = true) :
    ((m,d,t) :: es).all (escapeArm p n) = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨leg, next⟩, rest⟩

open Circuit

def arm (p : Position) (past : List Position) (n : Nat) (e : Move × Move × Tree) :=
  let (a,d,u) := e
  let q := applyMove p a
  let r := applyMove q d
  (fastLegalMoves p).contains a && okMove q d && Fast.fastInCheck r.board r.sideToMove &&
    test n (p :: past) r u

theorem fork {past : List Position} {es : List (Move × Move × Tree)}
    (cover : (!(fastLegalMoves p).isEmpty &&
      (fastLegalMoves p).all (fun a => es.any fun e => e.1 == a)) = true)
    (arms : es.all (arm p past n) = true) : test (n+1) past p (.fork es) = true :=
  (Bool.and_eq_true _ _).mpr ⟨cover, arms⟩

theorem cons {past : List Position} {es : List (Move × Move × Tree)} {a d : Move} {u : Tree}
    (leg : ((fastLegalMoves p).contains a && okMove (applyMove p a) d &&
      Fast.fastInCheck (applyMove (applyMove p a) d).board
        (applyMove (applyMove p a) d).sideToMove) = true)
    (next : test n (p :: past) (applyMove (applyMove p a) d) u = true)
    (rest : es.all (arm p past n) = true) :
    ((a,d,u) :: es).all (arm p past n) = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨leg, next⟩, rest⟩

end SolveChess.Reflect.Split.Develop.CheckRun
