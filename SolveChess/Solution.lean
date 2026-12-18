import SolveChess.Termination

/-!
# Formalization of Weakly Solving Chess

This module formalizes what it means to weakly solve chess from the standard starting
position under the 2023 FIDE Laws of Chess, together with the related notions of
ultra-weak and strong solutions:

- `Strategy c`: a deterministic strategy for player `c` prescribing a move or draw claim
- `Guarantees c strat P s`: inductive proof that `strat` covers every legal opponent
  response (including opponent draw claims), only makes legal moves/claims, terminates
  in finitely many moves, and guarantees an outcome satisfying `P`
- `WeakSolution`: explicit winning strategy for White, winning strategy for Black, or
  mutual drawing strategies for both White and Black from `initialState`
- `UltraWeakSolution`: proves the game-theoretic outcome without exhibiting strategies
- `StrongSolution`: gives optimal strategies from every legally reachable game state
- `PlayOutcome` and `guarantees_vs_guarantees`: head-to-head soundness against any
  legal opponent strategy, implying uniqueness of the solved outcome
- `exists_weakSolution` / `exists_strongSolution`: Zermelo's determinacy theorem for
  2023 FIDE chess, proved via `stateMeasure`
-/

namespace SolveChess

/-! ## Strategies and Guarantees -/

/-- A deterministic strategy for player `c`, prescribing an `Action` (a move or draw claim)
    at each game state. Only its values on ongoing states where it is `c`'s turn and that
    are reachable under `strat` are constrained by `Guarantees`. -/
abbrev Strategy (_ : Color) := GameState → Action

/-- `Guarantees c strat P s` means that from game state `s`, following `strat` guarantees
    that every resulting game terminates in finitely many moves with an outcome satisfying `P`,
    that every move or draw claim made by `strat` is legal, and that every legal opponent
    move and every valid opponent draw claim is covered. -/
inductive Guarantees (c : Color) (strat : Strategy c) (P : Outcome → Prop) : GameState → Prop where
  | terminal {s : GameState} {o : Outcome} :
      AutomaticOutcome s o →
      P o →
      Guarantees c strat P s
  | ownDrawNow {s : GameState} :
      Ongoing s →
      s.position.sideToMove = c →
      strat s = .claimDrawNow →
      CanClaimDrawNow s →
      P .draw →
      Guarantees c strat P s
  | ownDrawWithMove {s : GameState} {m : Move} :
      Ongoing s →
      s.position.sideToMove = c →
      strat s = .claimDrawWithMove m →
      IsLegalMove s.position m →
      CanClaimDrawAfter s m →
      P .draw →
      Guarantees c strat P s
  | ownMove {s : GameState} {m : Move} :
      Ongoing s →
      s.position.sideToMove = c →
      strat s = .move m →
      IsLegalMove s.position m →
      Guarantees c strat P (stepState s m) →
      Guarantees c strat P s
  | oppTurn {s : GameState} :
      Ongoing s →
      s.position.sideToMove = c.opponent →
      (CanClaimDrawNow s → P .draw) →
      (∀ m : Move, IsLegalMove s.position m → CanClaimDrawAfter s m → P .draw) →
      (∀ m : Move, IsLegalMove s.position m → Guarantees c strat P (stepState s m)) →
      Guarantees c strat P s

theorem Guarantees.mono {c : Color} {strat : Strategy c} {P Q : Outcome → Prop} {s : GameState}
    (h : Guarantees c strat P s) (himp : ∀ o, P o → Q o) :
    Guarantees c strat Q s := by
  induction h with
  | terminal haut hp => exact Guarantees.terminal haut (himp _ hp)
  | ownDrawNow hong hside hact hclaim hp =>
    exact Guarantees.ownDrawNow hong hside hact hclaim (himp _ hp)
  | ownDrawWithMove hong hside hact hleg hclaim hp =>
    exact Guarantees.ownDrawWithMove hong hside hact hleg hclaim (himp _ hp)
  | ownMove hong hside hact hleg _ ih =>
    exact Guarantees.ownMove hong hside hact hleg ih
  | oppTurn hong hside hnow hafter _ ih =>
    exact Guarantees.oppTurn hong hside
      (fun h => himp _ (hnow h))
      (fun m hleg hcl => himp _ (hafter m hleg hcl))
      (fun m hleg => ih m hleg)

/-- `strat` forces a checkmate win for `c` from state `s` against every legal response. -/
def ForcesWin (c : Color) (strat : Strategy c) (s : GameState) : Prop :=
  Guarantees c strat (Outcome.winsFor c) s

/-- `strat` guarantees at least a draw (win or draw) for `c` from state `s`
    against every legal response. -/
def ForcesAtLeastDraw (c : Color) (strat : Strategy c) (s : GameState) : Prop :=
  Guarantees c strat (Outcome.atLeastDrawFor c) s

/-- `strat` is a legal (well-defined, terminating) strategy for `c` from state `s`. -/
def IsLegalStrategy (c : Color) (strat : Strategy c) (s : GameState) : Prop :=
  Guarantees c strat (fun _ => True) s

theorem ForcesWin.toForcesAtLeastDraw {c : Color} {strat : Strategy c} {s : GameState}
    (h : ForcesWin c strat s) : ForcesAtLeastDraw c strat s :=
  h.mono fun _ ho => Or.inl ho

theorem ForcesAtLeastDraw.toIsLegalStrategy {c : Color} {strat : Strategy c} {s : GameState}
    (h : ForcesAtLeastDraw c strat s) : IsLegalStrategy c strat s :=
  h.mono fun _ _ => trivial

theorem ForcesWin.toIsLegalStrategy {c : Color} {strat : Strategy c} {s : GameState}
    (h : ForcesWin c strat s) : IsLegalStrategy c strat s :=
  h.mono fun _ _ => trivial

/-! ## Weak, Ultra-Weak, and Strong Solutions -/

/-- A game-theoretic solution from a given game state `s`:
    identifies the outcome under perfect play and provides the explicit winning or
    drawing strategy (or strategies) together with correctness proofs. -/
inductive SolutionFrom (s : GameState) : Type where
  | whiteWins
      (whiteStrategy : Strategy .white)
      (proof : ForcesWin .white whiteStrategy s)
  | blackWins
      (blackStrategy : Strategy .black)
      (proof : ForcesWin .black blackStrategy s)
  | draw
      (whiteStrategy : Strategy .white)
      (whiteProof : ForcesAtLeastDraw .white whiteStrategy s)
      (blackStrategy : Strategy .black)
      (blackProof : ForcesAtLeastDraw .black blackStrategy s)

/-- The game-theoretic outcome established by a `SolutionFrom s`. -/
def SolutionFrom.outcome {s : GameState} : SolutionFrom s → Outcome
  | .whiteWins _ _ => .whiteWins
  | .blackWins _ _ => .blackWins
  | .draw _ _ _ _ => .draw

/-- **A weak solution to chess** (from the standard starting position `initialState`):
    - `whiteWins`: an explicit White strategy that forces checkmate against all Black play.
    - `blackWins`: an explicit Black strategy that forces checkmate against all White play.
    - `draw`: strategies for both White and Black, each guaranteeing at least a
      draw against every legal response by the opponent.

    This type also admits noncomputable inhabitants. To solve chess,
    exhibit a specific constructor with executable strategies and prove its
    `ForcesWin` or both `ForcesAtLeastDraw` obligations. -/
abbrev WeakSolution : Type := SolutionFrom initialState

/-- Propositional statement that game state `s` has game-theoretic value `o`
    (existence of optimal strategies without exhibiting them as data). -/
def HasValue (s : GameState) : Outcome → Prop
  | .whiteWins => ∃ w : Strategy .white, ForcesWin .white w s
  | .blackWins => ∃ b : Strategy .black, ForcesWin .black b s
  | .draw =>
      (∃ w : Strategy .white, ForcesAtLeastDraw .white w s) ∧
      (∃ b : Strategy .black, ForcesAtLeastDraw .black b s)

theorem SolutionFrom.hasValue {s : GameState} (sol : SolutionFrom s) :
    HasValue s sol.outcome := by
  cases sol with
  | whiteWins w pw => exact ⟨w, pw⟩
  | blackWins b pb => exact ⟨b, pb⟩
  | draw w pw b pb => exact ⟨⟨w, pw⟩, ⟨b, pb⟩⟩

/-- **An ultra-weak solution to chess**: determines and proves the game-theoretic outcome
    from `initialState`, without needing to exhibit explicit strategies as data. -/
structure UltraWeakSolution : Type where
  outcome : Outcome
  proof : HasValue initialState outcome

/-- Every weak solution immediately yields an ultra-weak solution by forgetting the
    explicit strategy data. -/
def WeakSolution.toUltraWeak (sol : WeakSolution) : UltraWeakSolution where
  outcome := sol.outcome
  proof := sol.hasValue

/-- **A strong solution to chess**: provides a solution (outcome and optimal
    strategies) from every game state legally reachable from `initialState`. -/
abbrev StrongSolution : Type :=
  (s : GameState) → ReachableState s → SolutionFrom s

/-- Every strong solution immediately restricts to a weak solution at `initialState`. -/
def StrongSolution.toWeak (sol : StrongSolution) : WeakSolution :=
  sol initialState ReachableState.initial

/-! ## Head-to-Head Play and Soundness -/

/-- `PlayOutcome w b s o` holds when pitting White's strategy `w` against Black's
    strategy `b` from state `s` follows legal moves/claims and terminates with outcome `o`. -/
inductive PlayOutcome (w : Strategy .white) (b : Strategy .black) : GameState → Outcome → Prop where
  | terminal {s : GameState} {o : Outcome} :
      AutomaticOutcome s o →
      PlayOutcome w b s o
  | whiteClaimDrawNow {s : GameState} :
      Ongoing s →
      s.position.sideToMove = .white →
      w s = .claimDrawNow →
      CanClaimDrawNow s →
      PlayOutcome w b s .draw
  | whiteClaimDrawWithMove {s : GameState} {m : Move} :
      Ongoing s →
      s.position.sideToMove = .white →
      w s = .claimDrawWithMove m →
      IsLegalMove s.position m →
      CanClaimDrawAfter s m →
      PlayOutcome w b s .draw
  | whiteMove {s : GameState} {m : Move} {o : Outcome} :
      Ongoing s →
      s.position.sideToMove = .white →
      w s = .move m →
      IsLegalMove s.position m →
      PlayOutcome w b (stepState s m) o →
      PlayOutcome w b s o
  | blackClaimDrawNow {s : GameState} :
      Ongoing s →
      s.position.sideToMove = .black →
      b s = .claimDrawNow →
      CanClaimDrawNow s →
      PlayOutcome w b s .draw
  | blackClaimDrawWithMove {s : GameState} {m : Move} :
      Ongoing s →
      s.position.sideToMove = .black →
      b s = .claimDrawWithMove m →
      IsLegalMove s.position m →
      CanClaimDrawAfter s m →
      PlayOutcome w b s .draw
  | blackMove {s : GameState} {m : Move} {o : Outcome} :
      Ongoing s →
      s.position.sideToMove = .black →
      b s = .move m →
      IsLegalMove s.position m →
      PlayOutcome w b (stepState s m) o →
      PlayOutcome w b s o

/-- Playing two deterministic strategies against each other yields at most one outcome. -/
theorem PlayOutcome.unique {w : Strategy .white} {b : Strategy .black}
    {s : GameState} {o₁ o₂ : Outcome}
    (h₁ : PlayOutcome w b s o₁) (h₂ : PlayOutcome w b s o₂) : o₁ = o₂ := by
  induction h₁ with
  | terminal haut₁ =>
    cases h₂ with
    | terminal haut₂ => exact haut₁.unique haut₂
    | whiteClaimDrawNow hong _ _ _ => exact absurd ⟨_, haut₁⟩ hong
    | whiteClaimDrawWithMove hong _ _ _ _ => exact absurd ⟨_, haut₁⟩ hong
    | whiteMove hong _ _ _ _ => exact absurd ⟨_, haut₁⟩ hong
    | blackClaimDrawNow hong _ _ _ => exact absurd ⟨_, haut₁⟩ hong
    | blackClaimDrawWithMove hong _ _ _ _ => exact absurd ⟨_, haut₁⟩ hong
    | blackMove hong _ _ _ _ => exact absurd ⟨_, haut₁⟩ hong
  | whiteClaimDrawNow hong hside hw _ =>
    cases h₂ with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | whiteClaimDrawNow _ _ _ _ | whiteClaimDrawWithMove _ _ _ _ _
    | blackClaimDrawNow _ _ _ _ | blackClaimDrawWithMove _ _ _ _ _ => rfl
    | whiteMove _ _ hw₂ _ _ => rw [hw] at hw₂; contradiction
    | blackMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
  | whiteClaimDrawWithMove hong hside hw _ _ =>
    cases h₂ with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | whiteClaimDrawNow _ _ _ _ | whiteClaimDrawWithMove _ _ _ _ _
    | blackClaimDrawNow _ _ _ _ | blackClaimDrawWithMove _ _ _ _ _ => rfl
    | whiteMove _ _ hw₂ _ _ => rw [hw] at hw₂; contradiction
    | blackMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
  | whiteMove hong hside hw _ _ ih =>
    cases h₂ with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | whiteClaimDrawNow _ _ hw₂ _ => rw [hw] at hw₂; contradiction
    | whiteClaimDrawWithMove _ _ hw₂ _ _ => rw [hw] at hw₂; contradiction
    | whiteMove _ _ hw₂ _ hplay₂ =>
      rw [hw] at hw₂
      injection hw₂ with hm
      subst hm
      exact ih hplay₂
    | blackClaimDrawNow _ hside₂ _ _ => rw [hside] at hside₂; contradiction
    | blackClaimDrawWithMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
    | blackMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
  | blackClaimDrawNow hong hside hb _ =>
    cases h₂ with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | whiteClaimDrawNow _ _ _ _ | whiteClaimDrawWithMove _ _ _ _ _
    | blackClaimDrawNow _ _ _ _ | blackClaimDrawWithMove _ _ _ _ _ => rfl
    | whiteMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
    | blackMove _ _ hb₂ _ _ => rw [hb] at hb₂; contradiction
  | blackClaimDrawWithMove hong hside hb _ _ =>
    cases h₂ with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | whiteClaimDrawNow _ _ _ _ | whiteClaimDrawWithMove _ _ _ _ _
    | blackClaimDrawNow _ _ _ _ | blackClaimDrawWithMove _ _ _ _ _ => rfl
    | whiteMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
    | blackMove _ _ hb₂ _ _ => rw [hb] at hb₂; contradiction
  | blackMove hong hside hb _ _ ih =>
    cases h₂ with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | whiteClaimDrawNow _ hside₂ _ _ => rw [hside] at hside₂; contradiction
    | whiteClaimDrawWithMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
    | whiteMove _ hside₂ _ _ _ => rw [hside] at hside₂; contradiction
    | blackClaimDrawNow _ _ hb₂ _ => rw [hb] at hb₂; contradiction
    | blackClaimDrawWithMove _ _ hb₂ _ _ => rw [hb] at hb₂; contradiction
    | blackMove _ _ hb₂ _ hplay₂ =>
      rw [hb] at hb₂
      injection hb₂ with hm
      subst hm
      exact ih hplay₂

/-- Fundamental clash theorem: if White's strategy `w` guarantees `P` and Black's strategy
    `b` guarantees `Q` from state `s`, then playing `w` against `b` terminates with an
    outcome `o` satisfying both `P o` and `Q o`. -/
theorem guarantees_vs_guarantees {w : Strategy .white} {b : Strategy .black}
    {P Q : Outcome → Prop} {s : GameState}
    (hw : Guarantees .white w P s) (hb : Guarantees .black b Q s) :
    ∃ o : Outcome, PlayOutcome w b s o ∧ P o ∧ Q o := by
  induction hw with
  | terminal haut hp =>
    cases hb with
    | terminal haut' hq =>
      have heq := haut.unique haut'
      subst heq
      exact ⟨_, PlayOutcome.terminal haut, hp, hq⟩
    | ownDrawNow hong _ _ _ _ => exact absurd ⟨_, haut⟩ hong
    | ownDrawWithMove hong _ _ _ _ _ => exact absurd ⟨_, haut⟩ hong
    | ownMove hong _ _ _ _ => exact absurd ⟨_, haut⟩ hong
    | oppTurn hong _ _ _ _ => exact absurd ⟨_, haut⟩ hong
  | ownDrawNow hong hside hwact hclaim hp =>
    cases hb with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | ownDrawNow _ hside' _ _ _ => rw [hside] at hside'; contradiction
    | ownDrawWithMove _ hside' _ _ _ _ => rw [hside] at hside'; contradiction
    | ownMove _ hside' _ _ _ => rw [hside] at hside'; contradiction
    | oppTurn _ _ hqnow _ _ =>
      exact ⟨.draw, PlayOutcome.whiteClaimDrawNow hong hside hwact hclaim, hp, hqnow hclaim⟩
  | ownDrawWithMove hong hside hwact hleg hclaim hp =>
    cases hb with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | ownDrawNow _ hside' _ _ _ => rw [hside] at hside'; contradiction
    | ownDrawWithMove _ hside' _ _ _ _ => rw [hside] at hside'; contradiction
    | ownMove _ hside' _ _ _ => rw [hside] at hside'; contradiction
    | oppTurn _ _ _ hqafter _ =>
      exact ⟨.draw, PlayOutcome.whiteClaimDrawWithMove hong hside hwact hleg hclaim,
        hp, hqafter _ hleg hclaim⟩
  | ownMove hong hside hwact hleg _ ih =>
    cases hb with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | ownDrawNow _ hside' _ _ _ => rw [hside] at hside'; contradiction
    | ownDrawWithMove _ hside' _ _ _ _ => rw [hside] at hside'; contradiction
    | ownMove _ hside' _ _ _ => rw [hside] at hside'; contradiction
    | oppTurn _ _ _ _ hqstep =>
      rcases ih (hqstep _ hleg) with ⟨o, hplay, hp, hq⟩
      exact ⟨o, PlayOutcome.whiteMove hong hside hwact hleg hplay, hp, hq⟩
  | oppTurn hong hside hpnow hpafter _ ih =>
    cases hb with
    | terminal haut => exact absurd ⟨_, haut⟩ hong
    | ownDrawNow _ hside' hbact hclaim hq =>
      exact ⟨.draw, PlayOutcome.blackClaimDrawNow hong hside' hbact hclaim, hpnow hclaim, hq⟩
    | ownDrawWithMove _ hside' hbact hleg hclaim hq =>
      exact ⟨.draw, PlayOutcome.blackClaimDrawWithMove hong hside' hbact hleg hclaim,
        hpafter _ hleg hclaim, hq⟩
    | ownMove _ hside' hbact hleg hqstep =>
      rcases ih _ hleg hqstep with ⟨o, hplay, hp, hq⟩
      exact ⟨o, PlayOutcome.blackMove hong hside' hbact hleg hplay, hp, hq⟩
    | oppTurn _ hside' _ _ _ =>
      simp only [Color.opponent] at hside hside'
      rw [hside] at hside'; contradiction

/-- A White winning strategy beats every legal Black strategy. -/
theorem ForcesWin.play_white {w : Strategy .white} {b : Strategy .black} {s : GameState}
    (hw : ForcesWin .white w s) (hb : IsLegalStrategy .black b s) :
    PlayOutcome w b s .whiteWins := by
  rcases guarantees_vs_guarantees hw hb with ⟨o, hplay, ho, _⟩
  simp only [Outcome.winsFor, winnerOf_white] at ho
  subst ho
  exact hplay

/-- A Black winning strategy beats every legal White strategy. -/
theorem ForcesWin.play_black {w : Strategy .white} {b : Strategy .black} {s : GameState}
    (hw : IsLegalStrategy .white w s) (hb : ForcesWin .black b s) :
    PlayOutcome w b s .blackWins := by
  rcases guarantees_vs_guarantees hw hb with ⟨o, hplay, _, ho⟩
  simp only [Outcome.winsFor, winnerOf_black] at ho
  subst ho
  exact hplay

/-- Two mutual drawing strategies played against each other result in a draw. -/
theorem ForcesAtLeastDraw.play_draw {w : Strategy .white} {b : Strategy .black} {s : GameState}
    (hw : ForcesAtLeastDraw .white w s) (hb : ForcesAtLeastDraw .black b s) :
    PlayOutcome w b s .draw := by
  rcases guarantees_vs_guarantees hw hb with ⟨o, hplay, hwo, hbo⟩
  rcases hwo with rfl | rfl
  · rcases hbo with h | h <;> cases h
  · exact hplay

/-! ## Uniqueness of the Game-Theoretic Outcome -/

theorem HasValue.unique {s : GameState} {o₁ o₂ : Outcome}
    (h₁ : HasValue s o₁) (h₂ : HasValue s o₂) : o₁ = o₂ := by
  cases o₁ <;> cases o₂
  · rfl
  · rcases h₁ with ⟨w, hw⟩
    rcases h₂ with ⟨_, ⟨b, hb⟩⟩
    rcases guarantees_vs_guarantees hw hb with ⟨o, _, hwo, hbo⟩
    simp only [Outcome.winsFor, winnerOf_white] at hwo
    subst hwo
    rcases hbo with h | h <;> cases h
  · rcases h₁ with ⟨w, hw⟩
    rcases h₂ with ⟨b, hb⟩
    rcases guarantees_vs_guarantees hw hb with ⟨o, _, hwo, hbo⟩
    simp only [Outcome.winsFor, winnerOf_white, winnerOf_black] at hwo hbo
    rw [hwo] at hbo; cases hbo
  · rcases h₁ with ⟨_, ⟨b, hb⟩⟩
    rcases h₂ with ⟨w, hw⟩
    rcases guarantees_vs_guarantees hw hb with ⟨o, _, hwo, hbo⟩
    simp only [Outcome.winsFor, winnerOf_white] at hwo
    subst hwo
    rcases hbo with h | h <;> cases h
  · rfl
  · rcases h₁ with ⟨⟨w, hw⟩, _⟩
    rcases h₂ with ⟨b, hb⟩
    rcases guarantees_vs_guarantees hw hb with ⟨o, _, hwo, hbo⟩
    simp only [Outcome.winsFor, winnerOf_black] at hbo
    subst hbo
    rcases hwo with h | h <;> cases h
  · rcases h₁ with ⟨b, hb⟩
    rcases h₂ with ⟨w, hw⟩
    rcases guarantees_vs_guarantees hw hb with ⟨o, _, hwo, hbo⟩
    simp only [Outcome.winsFor, winnerOf_white, winnerOf_black] at hwo hbo
    rw [hwo] at hbo; cases hbo
  · rcases h₁ with ⟨b, hb⟩
    rcases h₂ with ⟨⟨w, hw⟩, _⟩
    rcases guarantees_vs_guarantees hw hb with ⟨o, _, hwo, hbo⟩
    simp only [Outcome.winsFor, winnerOf_black] at hbo
    subst hbo
    rcases hwo with h | h <;> cases h
  · rfl

theorem SolutionFrom.outcome_unique {s : GameState} (sol₁ sol₂ : SolutionFrom s) :
    sol₁.outcome = sol₂.outcome :=
  HasValue.unique sol₁.hasValue sol₂.hasValue

/-- Any two weak solutions to chess must agree on the outcome. -/
theorem WeakSolution.outcome_unique (sol₁ sol₂ : WeakSolution) :
    sol₁.outcome = sol₂.outcome :=
  SolutionFrom.outcome_unique sol₁ sol₂

/-- Any two ultra-weak solutions to chess must agree on the outcome. -/
theorem UltraWeakSolution.outcome_unique (sol₁ sol₂ : UltraWeakSolution) :
    sol₁.outcome = sol₂.outcome :=
  HasValue.unique sol₁.proof sol₂.proof

/-! ## Zermelo's Determinacy Theorem for 2023 FIDE Chess -/

section Determinacy

/-- A strategy that chooses legal actions on its turns is legal from any
    starting state. The proof uses a classical case split because the rules
    define dead positions by reachability without a decision procedure. -/
theorem IsLegalStrategy.of_local {c : Color} {strat : Strategy c}
    (hlegal : ∀ t : GameState, Ongoing t → t.position.sideToMove = c →
      IsLegalAction t (strat t)) (s : GameState) : IsLegalStrategy c strat s := by
  by_cases hterm : ∃ o, AutomaticOutcome s o
  · obtain ⟨_, h⟩ := hterm
    exact Guarantees.terminal h trivial
  have hong : Ongoing s := hterm
  have next (m : Move) (_h : IsLegalMove s.position m) :
      IsLegalStrategy c strat (stepState s m) :=
    IsLegalStrategy.of_local hlegal (stepState s m)
  by_cases hturn : s.position.sideToMove = c
  · have h := (hlegal s hong hturn).2
    cases ha : strat s with
    | move m =>
      rw [ha] at h
      exact Guarantees.ownMove hong hturn ha h (next m h)
    | claimDrawNow =>
      rw [ha] at h
      exact Guarantees.ownDrawNow hong hturn ha h trivial
    | claimDrawWithMove m =>
      rw [ha] at h
      exact Guarantees.ownDrawWithMove hong hturn ha h.1 h.2 trivial
  · have hopp : s.position.sideToMove = c.opponent := by
      cases ht : s.position.sideToMove <;> cases c <;> simp_all [Color.opponent]
    exact Guarantees.oppTurn hong hopp (fun _ => trivial) (fun _ _ _ => trivial) next
termination_by stateMeasure s
decreasing_by exact stateMeasure_lt_of_ongoing hong _h

open Classical in
/-- Minimax game-theoretic value of every `GameState`, defined by well-founded
    recursion on `stateMeasure`. -/
private noncomputable def gameValue (s : GameState) : Outcome :=
  if hterm : ∃ o : Outcome, AutomaticOutcome s o then
    Classical.choose hterm
  else
    match s.position.sideToMove with
    | .white =>
      if ∃ m : { m : Move // IsLegalMove s.position m },
          gameValue (stepState s m.1) = .whiteWins then
        .whiteWins
      else if CanClaimDrawNow s ∨
          ∃ m : { m : Move // IsLegalMove s.position m },
            CanClaimDrawAfter s m.1 ∨ gameValue (stepState s m.1) = .draw then
        .draw
      else
        .blackWins
    | .black =>
      if ∃ m : { m : Move // IsLegalMove s.position m },
          gameValue (stepState s m.1) = .blackWins then
        .blackWins
      else if CanClaimDrawNow s ∨
          ∃ m : { m : Move // IsLegalMove s.position m },
            CanClaimDrawAfter s m.1 ∨ gameValue (stepState s m.1) = .draw then
        .draw
      else
        .whiteWins
termination_by stateMeasure s
decreasing_by
  all_goals exact stateMeasure_lt_of_ongoing hterm m.2

private theorem gameValue_terminal {s : GameState} {o : Outcome}
    (haut : AutomaticOutcome s o) : gameValue s = o := by
  rw [gameValue]
  have hterm : ∃ o', AutomaticOutcome s o' := ⟨o, haut⟩
  rw [dif_pos hterm]
  exact (Classical.choose_spec hterm).unique haut

open Classical in
/-- A minimax policy for the determinacy proof. If defeat is forced, play
    any legal move. The final default is unreachable during play. -/
private noncomputable def optimalStrategy (c : Color) : Strategy c := fun s =>
  if hwin : ∃ m : Move, IsLegalMove s.position m ∧ gameValue (stepState s m) = winnerOf c then
    .move (Classical.choose hwin)
  else if CanClaimDrawNow s then
    .claimDrawNow
  else if hcd : ∃ m : Move, IsLegalMove s.position m ∧ CanClaimDrawAfter s m then
    .claimDrawWithMove (Classical.choose hcd)
  else if hdraw : ∃ m : Move, IsLegalMove s.position m ∧ gameValue (stepState s m) = .draw then
    .move (Classical.choose hdraw)
  else if hmove : HasLegalMove s.position then
    .move (Classical.choose hmove)
  else
    .claimDrawNow

private noncomputable abbrev optimalWhite := optimalStrategy .white
private noncomputable abbrev optimalBlack := optimalStrategy .black

/-- The fallback is legal even on the losing side of a forced win. -/
private theorem optimalStrategy_legal (c : Color) (s : GameState) :
    IsLegalStrategy c (optimalStrategy c) s := by
  apply IsLegalStrategy.of_local
  intro t hong _
  unfold optimalStrategy
  split
  · rename_i hwin
    exact ⟨hong, (Classical.choose_spec hwin).1⟩
  split
  · exact ⟨hong, ‹CanClaimDrawNow t›⟩
  split
  · rename_i hclaim
    exact ⟨hong, Classical.choose_spec hclaim⟩
  split
  · rename_i hdraw
    exact ⟨hong, (Classical.choose_spec hdraw).1⟩
  rw [dif_pos hong.hasLegalMove]
  exact ⟨hong, Classical.choose_spec hong.hasLegalMove⟩

open Classical in
/-- Soundness of `optimalWhite` and `optimalBlack` at every game state, proved by
    strong induction on `stateMeasure s`. -/
private theorem optimal_sound_aux : ∀ n : Nat, ∀ s : GameState, stateMeasure s = n →
    (gameValue s = .whiteWins → ForcesWin .white optimalWhite s) ∧
    (gameValue s = .blackWins → ForcesWin .black optimalBlack s) ∧
    (gameValue s = .draw →
      ForcesAtLeastDraw .white optimalWhite s ∧
      ForcesAtLeastDraw .black optimalBlack s) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hmeas
    by_cases hterm : ∃ o : Outcome, AutomaticOutcome s o
    · rcases hterm with ⟨o, haut⟩
      have hval : gameValue s = o := gameValue_terminal haut
      refine ⟨?_, ?_, ?_⟩
      · intro hw
        rw [hval] at hw
        subst hw
        exact Guarantees.terminal haut rfl
      · intro hb
        rw [hval] at hb
        subst hb
        exact Guarantees.terminal haut rfl
      · intro hd
        rw [hval] at hd
        subst hd
        exact ⟨Guarantees.terminal haut (Or.inr rfl), Guarantees.terminal haut (Or.inr rfl)⟩
    · have hong : Ongoing s := hterm
      have child_ih : ∀ m : Move, IsLegalMove s.position m →
          (gameValue (stepState s m) = .whiteWins →
            ForcesWin .white optimalWhite (stepState s m)) ∧
          (gameValue (stepState s m) = .blackWins →
            ForcesWin .black optimalBlack (stepState s m)) ∧
          (gameValue (stepState s m) = .draw →
            ForcesAtLeastDraw .white optimalWhite (stepState s m) ∧
            ForcesAtLeastDraw .black optimalBlack (stepState s m)) := by
        intro m hleg
        have hlt : stateMeasure (stepState s m) < n :=
          hmeas ▸ stateMeasure_lt_of_ongoing hong hleg
        exact ih (stateMeasure (stepState s m)) hlt (stepState s m) rfl
      cases hside : s.position.sideToMove with
      | white =>
        have hval_eq : gameValue s =
            if ∃ m : { m : Move // IsLegalMove s.position m },
                gameValue (stepState s m.1) = .whiteWins then
              Outcome.whiteWins
            else if CanClaimDrawNow s ∨
                ∃ m : { m : Move // IsLegalMove s.position m },
                  CanClaimDrawAfter s m.1 ∨ gameValue (stepState s m.1) = .draw then
              Outcome.draw
            else
              Outcome.blackWins := by
          conv => lhs; rw [gameValue]
          rw [dif_neg hterm, hside]
        by_cases hwin : ∃ m : Move, IsLegalMove s.position m ∧ gameValue (stepState s m) = .whiteWins
        · have hwin' : ∃ m : { m : Move // IsLegalMove s.position m },
              gameValue (stepState s m.1) = .whiteWins :=
            let ⟨m, hm, hv⟩ := hwin; ⟨⟨m, hm⟩, hv⟩
          have hgv : gameValue s = .whiteWins := by rw [hval_eq, if_pos hwin']
          refine ⟨?_, (fun h => by rw [hgv] at h; cases h), (fun h => by rw [hgv] at h; cases h)⟩
          intro _
          let m := Classical.choose hwin
          have hm : IsLegalMove s.position m ∧ gameValue (stepState s m) = .whiteWins :=
            Classical.choose_spec hwin
          have hact : optimalWhite s = .move m := by
            unfold optimalWhite optimalStrategy winnerOf
            rw [dif_pos hwin]
          exact Guarantees.ownMove hong hside hact hm.1 ((child_ih m hm.1).1 hm.2)
        · have hwin' : ¬ ∃ m : { m : Move // IsLegalMove s.position m },
              gameValue (stepState s m.1) = .whiteWins := fun ⟨⟨m, hm⟩, hv⟩ => hwin ⟨m, hm, hv⟩
          by_cases hdrawCond : CanClaimDrawNow s ∨
              ∃ m : { m : Move // IsLegalMove s.position m },
                CanClaimDrawAfter s m.1 ∨ gameValue (stepState s m.1) = .draw
          · have hgv : gameValue s = .draw := by rw [hval_eq, if_neg hwin', if_pos hdrawCond]
            refine ⟨(fun h => by rw [hgv] at h; cases h), (fun h => by rw [hgv] at h; cases h), ?_⟩
            intro _
            constructor
            · -- White forces at least a draw from `s`
              by_cases hnow : CanClaimDrawNow s
              · have hact : optimalWhite s = .claimDrawNow := by
                  unfold optimalWhite optimalStrategy winnerOf
                  rw [dif_neg hwin, if_pos hnow]
                exact Guarantees.ownDrawNow hong hside hact hnow (Or.inr rfl)
              · by_cases hcd : ∃ m : Move, IsLegalMove s.position m ∧ CanClaimDrawAfter s m
                · let m := Classical.choose hcd
                  have hm := Classical.choose_spec hcd
                  have hact : optimalWhite s = .claimDrawWithMove m := by
                    unfold optimalWhite optimalStrategy winnerOf
                    rw [dif_neg hwin, if_neg hnow, dif_pos hcd]
                  exact Guarantees.ownDrawWithMove hong hside hact hm.1 hm.2 (Or.inr rfl)
                · have hdraw : ∃ m : Move, IsLegalMove s.position m ∧
                      gameValue (stepState s m) = .draw := by
                    rcases hdrawCond with hnow' | ⟨⟨m, hleg⟩, hcl | hdv⟩
                    · exact absurd hnow' hnow
                    · exact absurd ⟨m, hleg, hcl⟩ hcd
                    · exact ⟨m, hleg, hdv⟩
                  let m := Classical.choose hdraw
                  have hm := Classical.choose_spec hdraw
                  have hact : optimalWhite s = .move m := by
                    unfold optimalWhite optimalStrategy winnerOf
                    rw [dif_neg hwin, if_neg hnow, dif_neg hcd, dif_pos hdraw]
                  exact Guarantees.ownMove hong hside hact hm.1 ((child_ih m hm.1).2.2 hm.2).1
            · -- Black forces at least a draw against all White actions from `s`
              refine Guarantees.oppTurn hong (by simp [hside, Color.opponent])
                (fun _ => Or.inr rfl)
                (fun _ _ _ => Or.inr rfl)
                (fun m hleg => ?_)
              cases hmv : gameValue (stepState s m) with
              | whiteWins => exact absurd ⟨m, hleg, hmv⟩ hwin
              | blackWins => exact ((child_ih m hleg).2.1 hmv).toForcesAtLeastDraw
              | draw => exact ((child_ih m hleg).2.2 hmv).2
          · -- Neither White win nor draw is available: Black forces a win!
            have hgv : gameValue s = .blackWins := by rw [hval_eq, if_neg hwin', if_neg hdrawCond]
            refine ⟨(fun h => by rw [hgv] at h; cases h), ?_, (fun h => by rw [hgv] at h; cases h)⟩
            intro _
            refine Guarantees.oppTurn hong (by simp [hside, Color.opponent])
              (fun hnow => absurd (Or.inl hnow) hdrawCond)
              (fun m hleg hcl => absurd (Or.inr ⟨⟨m, hleg⟩, Or.inl hcl⟩) hdrawCond)
              (fun m hleg => ?_)
            cases hmv : gameValue (stepState s m) with
            | whiteWins => exact absurd ⟨m, hleg, hmv⟩ hwin
            | draw => exact absurd (Or.inr ⟨⟨m, hleg⟩, Or.inr hmv⟩) hdrawCond
            | blackWins => exact (child_ih m hleg).2.1 hmv
      | black =>
        have hval_eq : gameValue s =
            if ∃ m : { m : Move // IsLegalMove s.position m },
                gameValue (stepState s m.1) = .blackWins then
              Outcome.blackWins
            else if CanClaimDrawNow s ∨
                ∃ m : { m : Move // IsLegalMove s.position m },
                  CanClaimDrawAfter s m.1 ∨ gameValue (stepState s m.1) = .draw then
              Outcome.draw
            else
              Outcome.whiteWins := by
          conv => lhs; rw [gameValue]
          rw [dif_neg hterm, hside]
        by_cases hwin : ∃ m : Move, IsLegalMove s.position m ∧ gameValue (stepState s m) = .blackWins
        · have hwin' : ∃ m : { m : Move // IsLegalMove s.position m },
              gameValue (stepState s m.1) = .blackWins :=
            let ⟨m, hm, hv⟩ := hwin; ⟨⟨m, hm⟩, hv⟩
          have hgv : gameValue s = .blackWins := by rw [hval_eq, if_pos hwin']
          refine ⟨(fun h => by rw [hgv] at h; cases h), ?_, (fun h => by rw [hgv] at h; cases h)⟩
          intro _
          let m := Classical.choose hwin
          have hm : IsLegalMove s.position m ∧ gameValue (stepState s m) = .blackWins :=
            Classical.choose_spec hwin
          have hact : optimalBlack s = .move m := by
            unfold optimalBlack optimalStrategy winnerOf
            rw [dif_pos hwin]
          exact Guarantees.ownMove hong hside hact hm.1 ((child_ih m hm.1).2.1 hm.2)
        · have hwin' : ¬ ∃ m : { m : Move // IsLegalMove s.position m },
              gameValue (stepState s m.1) = .blackWins := fun ⟨⟨m, hm⟩, hv⟩ => hwin ⟨m, hm, hv⟩
          by_cases hdrawCond : CanClaimDrawNow s ∨
              ∃ m : { m : Move // IsLegalMove s.position m },
                CanClaimDrawAfter s m.1 ∨ gameValue (stepState s m.1) = .draw
          · have hgv : gameValue s = .draw := by rw [hval_eq, if_neg hwin', if_pos hdrawCond]
            refine ⟨(fun h => by rw [hgv] at h; cases h), (fun h => by rw [hgv] at h; cases h), ?_⟩
            intro _
            constructor
            · -- White forces at least a draw against all Black actions from `s`
              refine Guarantees.oppTurn hong (by simp [hside, Color.opponent])
                (fun _ => Or.inr rfl)
                (fun _ _ _ => Or.inr rfl)
                (fun m hleg => ?_)
              cases hmv : gameValue (stepState s m) with
              | blackWins => exact absurd ⟨m, hleg, hmv⟩ hwin
              | whiteWins => exact ((child_ih m hleg).1 hmv).toForcesAtLeastDraw
              | draw => exact ((child_ih m hleg).2.2 hmv).1
            · -- Black forces at least a draw from `s`
              by_cases hnow : CanClaimDrawNow s
              · have hact : optimalBlack s = .claimDrawNow := by
                  unfold optimalBlack optimalStrategy winnerOf
                  rw [dif_neg hwin, if_pos hnow]
                exact Guarantees.ownDrawNow hong hside hact hnow (Or.inr rfl)
              · by_cases hcd : ∃ m : Move, IsLegalMove s.position m ∧ CanClaimDrawAfter s m
                · let m := Classical.choose hcd
                  have hm := Classical.choose_spec hcd
                  have hact : optimalBlack s = .claimDrawWithMove m := by
                    unfold optimalBlack optimalStrategy winnerOf
                    rw [dif_neg hwin, if_neg hnow, dif_pos hcd]
                  exact Guarantees.ownDrawWithMove hong hside hact hm.1 hm.2 (Or.inr rfl)
                · have hdraw : ∃ m : Move, IsLegalMove s.position m ∧
                      gameValue (stepState s m) = .draw := by
                    rcases hdrawCond with hnow' | ⟨⟨m, hleg⟩, hcl | hdv⟩
                    · exact absurd hnow' hnow
                    · exact absurd ⟨m, hleg, hcl⟩ hcd
                    · exact ⟨m, hleg, hdv⟩
                  let m := Classical.choose hdraw
                  have hm := Classical.choose_spec hdraw
                  have hact : optimalBlack s = .move m := by
                    unfold optimalBlack optimalStrategy winnerOf
                    rw [dif_neg hwin, if_neg hnow, dif_neg hcd, dif_pos hdraw]
                  exact Guarantees.ownMove hong hside hact hm.1 ((child_ih m hm.1).2.2 hm.2).2
          · -- Neither Black win nor draw is available: White forces a win!
            have hgv : gameValue s = .whiteWins := by rw [hval_eq, if_neg hwin', if_neg hdrawCond]
            refine ⟨?_, (fun h => by rw [hgv] at h; cases h), (fun h => by rw [hgv] at h; cases h)⟩
            intro _
            refine Guarantees.oppTurn hong (by simp [hside, Color.opponent])
              (fun hnow => absurd (Or.inl hnow) hdrawCond)
              (fun m hleg hcl => absurd (Or.inr ⟨⟨m, hleg⟩, Or.inl hcl⟩) hdrawCond)
              (fun m hleg => ?_)
            cases hmv : gameValue (stepState s m) with
            | blackWins => exact absurd ⟨m, hleg, hmv⟩ hwin
            | draw => exact absurd (Or.inr ⟨⟨m, hleg⟩, Or.inr hmv⟩) hdrawCond
            | whiteWins => exact (child_ih m hleg).1 hmv

/-- Every game state admits a noncomputable minimax solution. -/
private noncomputable def canonicalSolutionFrom (s : GameState) : SolutionFrom s :=
  have h := optimal_sound_aux (stateMeasure s) s rfl
  match hgv : gameValue s with
  | .whiteWins => SolutionFrom.whiteWins optimalWhite (h.1 hgv)
  | .blackWins => SolutionFrom.blackWins optimalBlack (h.2.1 hgv)
  | .draw => SolutionFrom.draw optimalWhite (h.2.2 hgv).1 optimalBlack (h.2.2 hgv).2

/-- **Zermelo's Determinacy Theorem for 2023 FIDE Chess**:
    a weak solution to chess mathematically exists. -/
theorem exists_weakSolution : Nonempty WeakSolution :=
  ⟨canonicalSolutionFrom initialState⟩

/-- Strong determinacy: a strong solution to chess mathematically exists. -/
theorem exists_strongSolution : Nonempty StrongSolution :=
  ⟨fun s _ => canonicalSolutionFrom s⟩

/-- Every game state has a unique game-theoretic value under perfect play. -/
theorem exists_unique_gameValue (s : GameState) :
    ∃ o : Outcome, HasValue s o ∧ ∀ o' : Outcome, HasValue s o' → o' = o := by
  let sol := canonicalSolutionFrom s
  exact ⟨sol.outcome, sol.hasValue, fun o' ho' => HasValue.unique ho' sol.hasValue⟩

end Determinacy

end SolveChess
