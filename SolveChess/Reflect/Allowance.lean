import SolveChess.Reflect.Block

/-! # How many non-checking moves does a win require?

Allow the attacker to spend one unit for a move that gives no check.
A defense must answer every legal move within the remaining allowance.
Checks leave the allowance unchanged. Mate is measured separately in plies.
-/

namespace SolveChess.Reflect.Split.Develop.Allowance

open Horizon OpeningCertificate Block

def cost (p : Position) (m : Move) : Nat :=
  let q := applyMove p m
  if Fast.fastInCheck q.board q.sideToMove then 0 else 1

theorem free (p : Position) (m : Move) : cost p m = 0 ↔ Checks p m := by
  simp [cost, Checks, Fast.fastInCheck_iff]

def spent (c : Color) : Position → List Move → Nat
  | _, [] => 0
  | p, m :: ms =>
    (if p.sideToMove = c then cost p m else 0) + spent c (applyMove p m) ms

def Within (c : Color) (g : Strategy c) (s : GameState) (b : Nat) : Prop :=
  ∀ ms, LegalLine s ms → Permits c g s ms → spent c s.position ms ≤ b

def Survive : Nat → Nat → Position → Prop
  | 0, _, _ => True
  | n+1, b, p => ∀ a, IsLegalMove p a → cost p a ≤ b →
      ∃ d, IsLegalMove (applyMove p a) d ∧
        Survive n (b - cost p a) (applyMove (applyMove p a) d)

variable {s : GameState} {p : Position} {c : Color} {g : Strategy c} {n k b : Nat}

theorem line_length {s : GameState} {ms : List Move} (line : LegalLine s ms) :
    ms.length ≤ stateMeasure s := by
  induction ms generalizing s with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    exact Nat.le_trans (Nat.succ_le_succ (ih line.2))
      (stateMeasure_lt_of_ongoing line.1.1 line.1.2)

theorem excludes (safe : Survive n b s.position) (turn : s.position.sideToMove = c)
    (win : ForcesBy c g s k) (limit : k ≤ 2*n) : ¬ Within c g s b := by
  induction n generalizing s k b with
  | zero =>
    have := win.2 [] trivial trivial (Shelter.winningMove win.1 turn).1
    omega
  | succ n ih =>
    intro bound
    obtain ⟨live,m,pick,leg⟩ := Shelter.winningMove win.1 turn
    have can := bound [m] ⟨⟨live,leg⟩,trivial⟩ ⟨fun _ => pick,trivial⟩
    simp [spent,turn] at can
    obtain ⟨d,legal,later⟩ := safe m leg can
    obtain ⟨line,plays,_⟩ := playPair win.1 turn pick leg legal
    apply ih (s := stepState (stepState s m) d) later
      (by simp [stepState,applyMove,turn]) (win.restrictTo line plays) (by simp; omega)
    intro ms good obey
    have h := bound (m :: d :: ms) ⟨line.1,line.2.1,good⟩ ⟨plays.1,plays.2.1,obey⟩
    simp only [spent,turn,if_true] at h
    have ne : (applyMove s.position m).sideToMove ≠ c := by simp [applyMove,turn]
    rw [if_neg ne, Nat.zero_add] at h
    change spent c (applyMove (applyMove s.position m) d) ms ≤ _
    omega

theorem mirror (safe : Survive n b p) : Survive n b (pos p) := by
  induction n generalizing p b with
  | zero => trivial
  | succ n ih =>
    intro a leg paid
    have eq : cost p (move a) = cost (pos p) a := by
      have h : Checks p (move a) ↔ Checks (pos p) a := by
        unfold Checks
        rw [← move_move a, apply_move, move_move (move a)]
        exact Reflect.check.symm
      simp only [cost, Fast.fastInCheck_iff]
      unfold Checks at h
      simp only [h]
    obtain ⟨d,can,next⟩ := safe (move a) (legal.mp (by simpa)) (eq.symm ▸ paid)
    rw [← move_move a, apply_move]
    refine ⟨move d,legal.mpr can,?_⟩
    rw [apply_move, move_move a, ← eq]
    exact ih next

def covered (p : Position) (b : Nat) (ms : List Move) : Bool :=
  (fastLegalMoves p).all fun a => decide (b < cost p a) || ms.contains a

def verify : Nat → Nat → Position → Tree → Bool
  | 0, _, _, _ => true
  | n+1, b, p, .fork es =>
    covered p b (es.map Prod.fst) &&
    es.all fun (a,d,t) => okMove (applyMove p a) d &&
      verify n (b - cost p a) (applyMove (applyMove p a) d) t

def arm (p : Position) (n b : Nat) (e : Move × Move × Tree) : Bool :=
  let (a,d,t) := e
  okMove (applyMove p a) d &&
    verify n (b - cost p a) (applyMove (applyMove p a) d) t

def Handles (n b : Nat) (p : Position) (ms : List Move) : Prop :=
  ∀ a ∈ ms, ∃ d, IsLegalMove (applyMove p a) d ∧
    Survive n (b - cost p a) (applyMove (applyMove p a) d)

theorem complete {ms : List Move} (cover : covered p b ms = true)
    (arms : Handles n b p ms) : Survive (n+1) b p := by
  intro a leg paid
  have h := List.all_eq_true.mp cover a ((mem_fastLegalMoves_iff _ _).mpr leg)
  exact arms a (List.contains_iff_mem.mp ((Bool.or_eq_true _ _).mp h |>.resolve_left
    fun h => Nat.not_lt.mpr paid (of_decide_eq_true h)))

private theorem step {es : List (Move × Move × Tree)}
    (ih : ∀ {p b t}, verify n b p t = true → Survive n b p)
    (h : es.all (arm p n b) = true) : Handles n b p (es.map Prod.fst) := by
  intro a mem
  obtain ⟨⟨m,d,t⟩,hit,rfl⟩ := List.mem_map.mp mem
  have test := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h _ hit)
  exact ⟨d,Contact.legal_ok test.1,ih test.2⟩

theorem sound {t : Tree} (h : verify n b p t = true) : Survive n b p := by
  induction n generalizing b p t with
  | zero => trivial
  | succ n ih =>
    cases t with
    | fork es =>
      have ok := (Bool.and_eq_true _ _).mp h
      exact complete ok.1 (step ih ok.2)

theorem batch (es : List (Move × Move × Tree))
    (h : es.all (arm p n b) = true) : Handles n b p (es.map Prod.fst) :=
  step (fun ok => sound ok) h

theorem join {xs ys : List Move} (l : Handles n b p xs) (r : Handles n b p ys) :
    Handles n b p (xs ++ ys) := by
  intro a mem
  exact (List.mem_append.mp mem).elim (l a) (r a)

theorem single {a d : Move} {left : Nat}
    (test : (okMove (applyMove p a) d && (b - cost p a == left)) = true)
    (next : Survive n left (applyMove (applyMove p a) d)) :
    Handles n b p [a] := by
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨legal,eq⟩ := (Bool.and_eq_true _ _).mp test
  exact ⟨d, Contact.legal_ok legal, (beq_iff_eq.mp eq).symm ▸ next⟩

end SolveChess.Reflect.Split.Develop.Allowance
