import SolveChess.Reflect.ConvergeBatch

/-! # Assemble the checked branches into one opening reduction

Each new request appears once. All branches that use it must pass
against that single provider. Take the minimum of the resulting bounds
so a player entering a common position can reuse any of the branches.
-/

namespace SolveChess.Reflect.Split.Develop.Converge

open Bounds Horizon Frozen OpeningReplay

def targets (gs : List Verified) := Table.ofList (gs.map fun g => g.group.target.entry)

structure Link where
  branch : Branch
  target : Request
  passed : branch.check target = true

def links (gs : List Verified) : List Link := gs.flatMap fun g =>
  g.group.branches.attach.map fun b =>
    ⟨b.val,g.group.target,List.all_eq_true.mp ((Bool.and_eq_true _ _).mp g.pass).2 _ b.property⟩

def sources (gs : List Verified) := Table.ofList ((links gs).map fun x => x.branch.root.entry)

variable {gs : List Verified} {d : Defense} {x : Link}

private def Paid (d : Defense) (x : Link) :=
  answers d.bound (Table.ofList [x.target.entry]) = true

private theorem payments (done : answers d.bound (targets gs) = true)
    (x : Link) (mem : x ∈ links gs) : Paid d x := by
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp mem
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  simp only [answers, targets, Table.ofList, List.toList_toArray] at done
  have pay := List.all_eq_true.mp done g.group.target.entry (List.mem_map.mpr ⟨g,hg,rfl⟩)
  simpa [Paid, answers, Table.ofList] using pay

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

/-- Each group contributes one new request regardless of its number of sources. -/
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

end SolveChess.Reflect.Split.Develop.Converge
