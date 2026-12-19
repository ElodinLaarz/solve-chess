import SolveChess.Entry.Necessary

/-! # Playing from one certified capture per offer

While the attacking army is intact, look for draw claims and then
for a capture with a checked continuation. Otherwise play the
checked suggestion or the planned knight or rook move. Once an attacker is gone the count
cannot increase, so the bound strategy takes over permanently.
-/

namespace SolveChess.Entry

open Contact Bounds Horizon Frozen

variable {c : Color} {h : Hint} {s : GameState} {p : Position} {m : Move} {hi : Upper}

def coveredCapture (hi : Upper) (p : Position) (m : Move) : Bool :=
  isCapture p m && hi (applyMove p m) == 0

def Covered (c : Color) (h : Hint) (hi : Upper) : Prop :=
  ∀ s, Offer c h s → ∃ m, IsLegalMove s.position m ∧ coveredCapture hi s.position m = true

def play (c : Color) (h : Hint) (hi : Upper) : Strategy c.opponent := fun s =>
  if size c s.position.board < 16 then resume c hi s
  else if CanClaimDrawNow s then .claimDrawNow
  else
    let ds := fastLegalMoves s.position
    match ds.find? (fun d => decide (CanClaimDrawAfter s d)) with
    | some d => .claimDrawWithMove d
    | none => .move ((ds.find? (coveredCapture hi s.position)).getD (choose c h s.position))

theorem nonincrease (c : Color) (leg : IsLegalMove p m) :
    size c (applyMove p m).board ≤ size c p.board := by
  by_cases side : c = p.sideToMove
  · rw [side, keep_moving leg]
    exact Nat.le_refl _
  rw [other side]
  exact Nat.le.intro (count_other leg)

private theorem switched (less : size c s.position.board < 16)
    (safe : ForcesAtLeastDraw c.opponent (resume c hi) s) :
    ForcesAtLeastDraw c.opponent (play c h hi) s := by
  induction safe with
  | terminal out outcome => exact .terminal out outcome
  | ownDrawNow live side pick claim ok =>
    exact .ownDrawNow live side (by simp [play, less, pick]) claim ok
  | ownDrawWithMove live side pick leg claim ok =>
    exact .ownDrawWithMove live side (by simp [play, less, pick]) leg claim ok
  | ownMove live side pick leg _ ih =>
    exact .ownMove live side (by simp [play, less, pick]) leg
      (ih (Nat.lt_of_le_of_lt (nonincrease c leg) less))
  | oppTurn live side now after _ ih =>
    exact .oppTurn live side now after fun _ leg =>
      ih _ leg (Nat.lt_of_le_of_lt (nonincrease c leg) less)

theorem Offer.continueWith (ok : ∀ p, UpperOK noKeys c hi p) (offer : Offer c h s)
    (leg : IsLegalMove s.position m) (test : coveredCapture hi s.position m = true) :
    ForcesAtLeastDraw c.opponent (play c h hi) (stepState s m) := by
  simp only [coveredCapture, Bool.and_eq_true, beq_iff_eq] at test
  have reduced := offer.reduced leg test.1
  apply switched (by rw [reduced.attackers]; decide)
  have eq : resume c hi = Bounds.defend noKeys c hi (claimLimit (stepState s m)) := by
    funext u
    simp [resume, Bounds.defend, Request, noKeys]
  rw [eq]
  exact Bounds.defend_safe ok (fun _ bad => by contradiction)
    (test.2.symm ▸ Nat.zero_le _) (fun mate =>
      Color.opponent_ne_self c (reduced.turn ▸ mate.2))

theorem defend {s : GameState} (ok : ∀ p, UpperOK noKeys c hi p) (cover : Covered c h hi)
    (before : Before c h s) :
    ForcesAtLeastDraw c.opponent (play c h hi) s := by
  have facts := before.facts
  by_cases over : ∃ o, AutomaticOutcome s o
  · obtain ⟨_, done⟩ := over
    refine .terminal done ?_
    cases done with
    | checkmate mate =>
      exact .inl (congrArg winnerOf (other (fun eq => facts.watch.safe ⟨mate, eq⟩)))
    | _ => exact .inr rfl
  by_cases side : s.position.sideToMove = c.opponent
  · have full := facts.attackers
    by_cases now : CanClaimDrawNow s
    · exact .ownDrawNow over side (by simp [play, full, now]) now (.inr rfl)
    cases claims : (fastLegalMoves s.position).find? (fun d => decide (CanClaimDrawAfter s d)) with
    | some d =>
      have leg := (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some claims)
      have test := List.find?_some claims
      have claim := of_decide_eq_true test
      exact .ownDrawWithMove over side (by simp [play, full, now, claims]) leg claim (.inr rfl)
    | none =>
      have later (d) (leg : IsLegalMove s.position d) : ¬ CanClaimDrawAfter s d :=
        fun h => List.find?_eq_none.mp claims d ((mem_fastLegalMoves_iff _ _).mpr leg)
          (decide_eq_true h)
      cases found : (fastLegalMoves s.position).find? (coveredCapture hi s.position) with
      | some d =>
        have leg := (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some found)
        have test := List.find?_some found
        have offer : Offer c h s :=
          ⟨before, over, side, ⟨d, leg, ((Bool.and_eq_true _ _).mp test).1⟩, now, later⟩
        exact .ownMove over side (by simp [play, full, now, claims, found]) leg
          (offer.continueWith ok leg test)
      | none =>
        have no : ¬ HasCapture s.position := by
          intro hit
          obtain ⟨d, leg, yes⟩ := cover _ ⟨before, over, side, hit, now, later⟩
          exact List.find?_eq_none.mp found d ((mem_fastLegalMoves_iff _ _).mpr leg) yes
        have leg := (facts.watch.choose side no h).1
        exact .ownMove over side (by simp [play, full, now, claims, found]) leg
          (defend ok cover (.step before over leg (fun _ => ⟨no, rfl⟩)))
  · exact .oppTurn over (opponent side) (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
      fun _ leg => defend ok cover (.step before over leg fun bad => (side bad).elim)
termination_by stateMeasure s
decreasing_by all_goals exact stateMeasure_lt_of_ongoing over leg

def finish {w b : Hint} (base : Forward.Defenses)
    (againstWhite : Covered .white w (base.bound .white))
    (againstBlack : Covered .black b (base.bound .black)) : WeakSolution :=
  .draw _ (defend (base.valid .black) againstBlack .start)
    _ (defend (base.valid .white) againstWhite .start)

end SolveChess.Entry
