import SolveChess.Horizon
import SolveChess.Frontier

/-! # Joining bounded play to a certified defense

At a cut, all still-live endpoints of the policy must be covered by a
second strategy. The initial history determines the changeover even
when a pawn move resets the halfmove clock.
-/

namespace SolveChess.Horizon

open OpeningCertificate Bounds

variable {c : Color} {s : GameState} {n : Nat} {d : Position → Move}

/-- Only actions from the current state onward can affect a guarantee. -/
theorem keepLaterActions {f g : Strategy c} {P : Outcome → Prop} (h : Guarantees c f P s)
    (agree : ∀ t : GameState, s.history.length ≤ t.history.length → f t = g t) :
    Guarantees c g P s := by
  induction h with
  | terminal outcome ok => exact .terminal outcome ok
  | ownDrawNow live side act claim ok =>
    exact .ownDrawNow live side ((agree _ (Nat.le_refl _)).symm.trans act) claim ok
  | ownDrawWithMove live side act leg claim ok =>
    exact .ownDrawWithMove live side ((agree _ (Nat.le_refl _)).symm.trans act) leg claim ok
  | ownMove live side act leg _ ih =>
    exact .ownMove live side ((agree _ (Nat.le_refl _)).symm.trans act) leg
      (ih fun t ht => agree t (Nat.le_trans (Nat.le_succ _) ht))
  | oppTurn live side now after _ ih =>
    exact .oppTurn live side now after fun m leg =>
      ih m leg fun t ht => agree t (Nat.le_trans (Nat.le_succ _) ht)

/-- Play the policy for exactly `n` plies, then consult `tail`. -/
def splice (s : GameState) (n : Nat) (c : Color) (d : Position → Move)
    (tail : Strategy c.opponent) : Strategy c.opponent :=
  fun t => if t.history.length < s.history.length + n then policy c d t else tail t

/-- Obligations at a cut, with histories retained for the next proof. -/
def AtCut (c : Color) (d : Position → Move) (n : Nat) (s : GameState)
    (P : GameState → Prop) : Prop :=
  ∀ ms : List Move, ms.length = n → LegalLine s ms →
    Permits c.opponent (policy c d) s ms → Ongoing (ms.foldl stepState s) →
    P (ms.foldl stepState s)

private theorem stopped (h : Holds c d n s.position) {f : Strategy c.opponent}
    (ended : ∃ o, AutomaticOutcome s o) : ForcesAtLeastDraw c.opponent f s := by
  obtain ⟨o, out⟩ := ended
  refine .terminal out ?_
  cases out with
  | checkmate mate =>
    exact .inl (congrArg winnerOf (opponent (fun eq => h.notMate ⟨mate, eq⟩)))
  | _ => exact .inr rfl

theorem Holds.join {tail : Strategy c.opponent} (h : Holds c d n s.position)
    (covered : AtCut c d n s (ForcesAtLeastDraw c.opponent tail)) :
    ForcesAtLeastDraw c.opponent (splice s n c d tail) s := by
  induction n generalizing s with
  | zero =>
    by_cases ended : ∃ o, AutomaticOutcome s o
    · exact stopped h ended
    apply keepLaterActions (covered [] rfl trivial trivial ended)
    intro t ht
    change s.history.length ≤ t.history.length at ht
    simp [splice, Nat.not_lt.mpr ht]
  | succ n ih =>
    by_cases ended : ∃ o, AutomaticOutcome s o
    · exact stopped h ended
    have go (m : Move) (leg : IsLegalMove s.position m)
        (permit : s.position.sideToMove = c.opponent → policy c d s = .move m)
        (next : Holds c d n (applyMove s.position m)) :
        ForcesAtLeastDraw c.opponent (splice s (n + 1) c d tail) (stepState s m) := by
      have eq : splice s (n + 1) c d tail = splice (stepState s m) n c d tail := by
        funext t
        simp only [splice, stepState, List.length_cons]
        rw [show s.history.length + (n + 1) = s.history.length + 1 + n by omega]
        rfl
      rw [eq]
      apply ih next
      intro ms len path keeps live
      exact covered (m :: ms) (by simp [len]) ⟨⟨ended, leg⟩, path⟩ ⟨permit, keeps⟩ live
    rw [Holds] at h
    split at h <;> rename_i side
    · refine .oppTurn ended (by simp [side]) (fun _ => .inr rfl)
        (fun _ _ _ => .inr rfl) fun m leg => ?_
      exact go m leg (fun e => (Color.self_ne_opponent _ (side.symm.trans e)).elim) (h m leg)
    · exact .ownMove ended (opponent side) (by simp [splice, policy]) h.1
        (go _ h.1 (fun _ => rfl) h.2)

/-- With no blocked keys, the bound strategy makes the same requests
    at any root threshold. This lets all endpoints share one strategy. -/
def resume (c : Color) (hi : Upper) : Strategy c.opponent :=
  Bounds.defend noKeys c hi 0

theorem Holds.continueWith {hi : Upper} (h : Holds c d n s.position)
    (ok : ∀ p, UpperOK noKeys c hi p)
    (bounds : AtCut c d n s (fun t => hi t.position ≤ t.halfMoveClock)) :
    ForcesAtLeastDraw c.opponent (splice s n c d (resume c hi)) s := by
  apply h.join
  intro ms len legal follows going
  have endSafe := (h.after (Nat.le_of_eq len) legal follows).notMate
  have proof := Bounds.defend_safe ok (fun _ bad => by contradiction)
    (bounds ms len legal follows going) endSafe
  have eq : resume c hi = Bounds.defend noKeys c hi (Frozen.claimLimit (ms.foldl stepState s)) := by
    funext t
    simp [resume, Bounds.defend, Frozen.Request, noKeys]
  rw [eq]
  exact proof

/-- A complete weak solution would follow if both frontiers could be
    covered. They need not use the same moves or the same depth. -/
def draw {w b : Position → Move} {i j : Nat} (base : Forward.Defenses)
    (black : Holds .white w i s.position) (white : Holds .black b j s.position)
    (againstWhite : AtCut .white w i s (fun t => base.bound .white t.position ≤ t.halfMoveClock))
    (againstBlack : AtCut .black b j s (fun t => base.bound .black t.position ≤ t.halfMoveClock)) :
    SolutionFrom s :=
  .draw _ (white.continueWith (base.valid .black) againstBlack)
    _ (black.continueWith (base.valid .white) againstWhite)

end SolveChess.Horizon
