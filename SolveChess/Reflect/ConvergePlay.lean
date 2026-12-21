import SolveChess.Reflect.ConvergeBatch

/-! # Assemble the checked branches into one opening reduction

Each group shares one list of external requests. Every branch must
pass against that list. Take the minimum of the resulting bounds
so a player entering a common position can reuse any of the branches.
-/

namespace SolveChess.Reflect.Split.Develop.Converge

open Bounds Horizon Frozen OpeningReplay

def targets (gs : List Verified) :=
  Table.ofList (gs.flatMap fun g => g.group.goals.map Request.entry)

structure Link where
  branch : Branch
  goals : List Request
  passed : branch.check goals = true

def links (gs : List Verified) : List Link := gs.flatMap fun g =>
  g.group.branches.attach.map fun b =>
    ⟨b.val,g.group.goals,List.all_eq_true.mp ((Bool.and_eq_true _ _).mp g.pass).2 _ b.property⟩

def sources (gs : List Verified) := Table.ofList ((links gs).map fun x => x.branch.root.entry)

variable {gs : List Verified} {d : Defense} {x : Link}

private def Paid (d : Defense) (x : Link) :=
  answers d.bound (Table.ofList (x.goals.map Request.entry)) = true

private theorem payments (done : answers d.bound (targets gs) = true)
    (x : Link) (mem : x ∈ links gs) : Paid d x := by
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp mem
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  simp only [answers, targets, Table.ofList, List.toList_toArray] at done
  simp only [Paid, answers, Table.ofList, List.toList_toArray]
  exact List.all_eq_true.mpr fun e h =>
    List.all_eq_true.mp done e (List.mem_flatMap.mpr ⟨g,hg,h⟩)

private def assemble (d : Defense) : (xs : List Link) → (∀ r ∈ xs, Paid d r) → Defense
  | [], _ => d
  | x :: xs, ok =>
    merge (Responses.extend blank d ((Bool.and_eq_true _ _).mp x.passed).2 (ok x (.head _)))
      (assemble d xs (fun r h => ok r (.tail _ h)))

private theorem supplied {xs : List Link} (paid : ∀ r ∈ xs, Paid d r) (mem : x ∈ xs) :
    (assemble d xs paid).bound x.branch.root.entry.position ≤ x.branch.root.entry.bound := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [assemble]
    rcases List.mem_cons.mp mem with eq | tail
    · subst y
      apply Nat.le_trans (Nat.min_le_left _ _)
      have restored := Responses.restores (d := d)
        ((Bool.and_eq_true _ _).mp x.passed).2 (paid x (.head _))
      exact of_decide_eq_true (List.all_eq_true.mp restored x.branch.root.entry
        (by simp [Branch.rows, Table.ofList]))
    exact Nat.le_trans (Nat.min_le_right _ _) (ih _ tail)

def together (done : answers d.bound (targets gs) = true) : Defense :=
  assemble d (links gs) (payments done)

/-- Each group contributes its requests once, regardless of the number of sources. -/
def reduce (gs : List Verified) : Responses.Reduction (sources gs) (targets gs) := by
  intro answer done
  refine ⟨together done, List.all_eq_true.mpr ?_⟩
  simp only [sources, Table.ofList, List.toList_toArray]
  intro e mem
  obtain ⟨l,h,rfl⟩ := List.mem_map.mp mem
  exact decide_eq_true (supplied (payments done) h)

private theorem play {s : GameState} {c : Color} {hi : Upper}
    (valid : ∀ p, UpperOK noKeys c hi p)
    (low : hi s.position ≤ s.halfMoveClock) (has : HasLegalMove s.position) :
    ForcesAtLeastDraw c.opponent (resume c hi) s := by
  have eq : resume c hi = Bounds.defend noKeys c hi (claimLimit s) := by
    funext t
    simp [resume, Bounds.defend, Frozen.Request, noKeys]
  rw [eq]
  exact defend_safe valid (fun _ h => by contradiction) low (fun h => h.1.2 has)

/-- The caller supplies one full-game defense covering the targets. The
    same two players can then start before any proposed checking move. -/
theorem players (done : answers d.bound (targets gs) = true) (mem : x ∈ links gs) :
    ForcesAtLeastDraw .black (resume .white (together done).bound)
      (endOf x.branch.root.direct) ∧
    ForcesAtLeastDraw .white (resume .black ((together done).bound ∘ pos))
      (endOf x.branch.root.other) := by
  have pass := x.passed
  simp only [Branch.check, Request.check, Bool.and_eq_true, sameKey_iff, beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,same⟩,direct⟩,other⟩,_⟩ := pass
  have low : (together done).bound (endOf x.branch.root.direct).position ≤ x.branch.root.clock :=
    supplied (payments done) mem
  refine ⟨play (together done).valid ?_ ⟨_,Contact.legal_ok direct⟩,
    play (Reflect.upper (together done).valid) ?_ ⟨_,Contact.legal_ok other⟩⟩
  · rw [a]
    exact low
  · rw [Function.comp_apply, (together done).respects _ _ same, b]
    exact low

/-- Check both actual prefixes. A bound by itself makes no promise
    for a position that is already mate for the attacker. -/
def histories (gs : List Verified) : Bool :=
  gs.all fun g => g.group.goals.all fun q =>
    pairOK 4 q.entry q.first q.tail && !Replay.mateB .white q.entry.position

def AtEither (q : Request) : Prop :=
  (∃ f, ForcesAtLeastDraw .black f (endOf q.direct)) ∨
  (∃ f, ForcesAtLeastDraw .white f (endOf q.other))

/-- The targets can be solved independently, even using different
    move orders. Existence of a common full-game bound is equivalent
    to existence of those individual strategies. The reverse direction
    uses the exact cutoff, which is expensive to compute. -/
theorem individual (ok : histories gs = true) :
    (∃ u : Defense, answers u.bound (targets gs) = true) ↔
    ∀ g ∈ gs, ∀ q ∈ g.group.goals, AtEither q := by
  have test (g : Verified) (hg : g ∈ gs) (q : Request) (hq : q ∈ g.group.goals) :
      pairOK 4 q.entry q.first q.tail = true ∧ ¬ Mate .white q.entry.position := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp ok g hg) q hq
    simpa only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Replay.mateB_iff] using h
  constructor
  · rintro ⟨u, paid⟩ g hg q hq
    simp only [targets, answers, Table.ofList, List.toList_toArray] at paid
    have le : u.bound q.entry.position ≤ q.entry.bound :=
      of_decide_eq_true (List.all_eq_true.mp paid _ (List.mem_flatMap.mpr
        ⟨g,hg,List.mem_map.mpr ⟨q,hq,rfl⟩⟩))
    obtain ⟨paths, notMate⟩ := test g hg q hq
    have no := upper_sound noKeys .white u.valid le notMate
    have h : Frozen.test (endOf q.direct) .white ≠ true := by
      intro win
      simp only [pairOK, Bool.and_eq_true, beq_iff_eq] at paths
      obtain ⟨⟨⟨⟨⟨⟨⟨_,fresh⟩,clock⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := paths
      rw [Request.direct, once_test fresh, clock] at win
      exact Bool.false_ne_true (no.symm.trans win)
    exact .inl ⟨_,refute_win h⟩
  intro safe
  let u : Defense := ⟨cutoff .white, cutoff_congr _, valid_cutoff _⟩
  refine ⟨u, ?_⟩
  simp only [targets, answers, Table.ofList, List.toList_toArray]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  apply decide_eq_true
  apply Nat.le_of_not_gt
  intro lt
  have early := Nat.lt_of_lt_of_le lt (cutoff_le .white q.entry.position)
  obtain ⟨_,direct,_,other⟩ := pair_wins (test g hg q hq).1 ((cutoff_iff early).mpr lt)
  rcases safe g hg q hq with ⟨_,hold⟩ | ⟨_,hold⟩
  · exact cannot_win (c := .white) hold (Frozen.test_iff.mpr direct)
  · exact cannot_win (c := .black) hold (Frozen.test_iff.mpr other)

end SolveChess.Reflect.Split.Develop.Converge
