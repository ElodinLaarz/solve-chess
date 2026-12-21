import SolveChess.Reflect.Intercept

/-! # Prevent promotion on the opponent's next two or three turns

This is a local property of legal moves. The second reply may depend
on the attack, and is needed only when there is a legal move to play.
-/

namespace SolveChess.Reflect.Split.Develop.Intercept

open Bounds Horizon OpeningCertificate

/-- Add a turn on which the opponent cannot promote. If play continues,
    the resulting position must admit the rest of the defense. -/
def another (finish : Position → Prop) (p : Position) : Prop :=
  ∃ d, IsLegalMove p d ∧ ∀ a, IsLegalMove (applyMove p d) a →
    a.promotion = none ∧
    ((∃ m, IsLegalMove (applyMove (applyMove p d) a) m) →
      finish (applyMove (applyMove p d) a))

def Twice := another CanPrevent
def Three := another Twice

variable {p q : Position} {m : Move}

/-- If White has no pawn beyond the fifth rank, the first push cannot
    promote or even reach the seventh rank. A double push starts on rank two. -/
def Behind (b : Board) (n : Nat) :=
  ∀ s : Square, b s = some ⟨.white,.pawn⟩ → s.rank.val ≤ n

private theorem at_destination {b : Board} {s t : Square} {v : Option Piece}
    (h : b.set t v s = some ⟨.white,.pawn⟩) :
    b s = some ⟨.white,.pawn⟩ ∨ (s = t ∧ v = some ⟨.white,.pawn⟩) := by
  by_cases eq : s = t
  · subst s
    exact .inr ⟨rfl,by simpa using h⟩
  exact .inl (by simpa [eq] using h)

private theorem rook {b : Board} {s a t : Square} {c : Color}
    (h : ((b.set a none).set t (some ⟨c,.rook⟩)) s = some ⟨.white,.pawn⟩) :
    b s = some ⟨.white,.pawn⟩ := by
  obtain h | ⟨_,bad⟩ := at_destination h
  · exact (at_destination h).resolve_right (by simp)
  · simp at bad

private theorem prior {b : Board} {s : Square}
    (h : applyBoard b m s = some ⟨.white,.pawn⟩) :
    b s = some ⟨.white,.pawn⟩ ∨
    (s = m.toSq ∧ b m.fromSq = some ⟨.white,.pawn⟩) := by
  unfold applyBoard at h
  cases eq : b m.fromSq with
  | none => simp [eq] at h; exact .inl h
  | some x =>
    simp only [eq] at h
    split at h
    · rename_i king
      have kingMove (hm : ((b.set m.fromSq none).set m.toSq (some x)) s =
          some ⟨.white,.pawn⟩) : b s = some ⟨.white,.pawn⟩ := by
        obtain hm | ⟨_,bad⟩ := at_destination hm
        · exact (at_destination hm).resolve_right (by simp)
        · cases bad
          cases king.1
      left
      apply kingMove
      repeat' split at h
      all_goals first | exact h | exact rook h
    · split at h
      · obtain h | ⟨rfl,next⟩ := at_destination h
        · obtain h | ⟨_,bad⟩ := at_destination h
          · obtain h | ⟨_,bad⟩ := at_destination h
            · exact .inl h
            · contradiction
          · contradiction
        · exact .inr ⟨rfl,next⟩
      · obtain h | ⟨rfl,next⟩ := at_destination h
        · obtain h | ⟨_,bad⟩ := at_destination h
          · exact .inl h
          · contradiction
        · cases x with
          | mk c k =>
            cases promo : m.promotion with
            | none => exact .inr ⟨rfl, by simpa [promo] using next⟩
            | some kind => simp [promo, kind.toPieceKind_ne_pawn] at next

private theorem preserved {n : Nat} (turn : p.sideToMove = .black) (leg : IsLegalMove p m)
    (h : Behind p.board n) : Behind (applyMove p m).board n := by
  intro s hs
  obtain old | ⟨_,src⟩ := prior hs
  · exact h s old
  have side := leg.1.2.2
  simp [src,turn] at side

private theorem one_step {n : Nat} (lt : n ≤ 5) (lo : 3 ≤ n)
    (turn : p.sideToMove = .white) (leg : IsLegalMove p m)
    (h : Behind p.board n) (src : p.board m.fromSq = some ⟨.white,.pawn⟩) :
    m.toSq.rank.val ≤ n + 1 ∧ m.promotion = none := by
  have spec := leg.1.2.2
  simp only [src] at spec
  have pawn : IsPseudoLegalPawnMove p m := spec.2
  have rank := h _ src
  have dest : m.toSq.rank.val ≤ n + 1 := by
    rcases pawn.2.2 with ⟨_,step,_⟩ | ⟨_,step,start,_⟩ | ⟨_,step,_⟩ | ep
    · simp [turn,Square.rankDiff,pawnDir] at step; omega
    · simp [turn,Square.rankDiff,pawnDir,pawnStartRank] at step start; omega
    · simp [turn,Square.rankDiff,pawnDir] at step; omega
    · have step := ep.2.2.1
      simp [turn,Square.rankDiff,pawnDir] at step
      omega
  refine ⟨dest,?_⟩
  cases hm : m.promotion with
  | none => rfl
  | some k =>
    have last := pawn.2.1.mpr (by simp [hm])
    simp [turn,pawnPromoRank] at last
    omega

private theorem advance {n : Nat} (lt : n ≤ 5) (lo : 3 ≤ n)
    (turn : p.sideToMove = .white) (leg : IsLegalMove p m) (h : Behind p.board n) :
    m.promotion = none ∧ Behind (applyMove p m).board (n+1) := by
  constructor
  · have spec := leg.1.2.2
    cases src : p.board m.fromSq with
    | none => simp [src] at spec
    | some x =>
      obtain ⟨c,k⟩ := x
      simp only [src, turn] at spec
      have : c = .white := spec.1
      subst c
      cases k with
      | pawn => exact (one_step lt lo turn leg h src).2
      | king => exact spec.2.elim And.left And.left
      | _ => exact spec.2.1
  intro s hs
  obtain old | ⟨eq,src⟩ := prior hs
  · exact Nat.le.step (h _ old)
  rw [eq]
  exact (one_step lt lo turn leg h src).1

def far (b : Board) (limit : Nat := 4) := Square.all.all fun s =>
  decide (s.rank.val ≤ limit) || b s != some ⟨.white,.pawn⟩

private theorem behind {b : Board} {n : Nat} (ok : far b n = true) : Behind b n := by
  intro s pawn
  have h := List.all_eq_true.mp ok s (Square.mem_all s)
  simpa [pawn] using h

/-- Reject a promotion before exploring quieter replies. Among moves
    that still need search, try advanced pawns first. -/
private def attacks (u : Position) (ok : Position → Bool) : Bool :=
  let moves := fastLegalMoves u
  let urgent := fun (m : Move) =>
    decide (4 ≤ m.fromSq.rank.val) && u.board m.fromSq == some ⟨.white, .pawn⟩
  moves.all (fun a => a.promotion.isNone) &&
    ((moves.filter urgent) ++ (moves.filter fun m => !urgent m)).all
      (fun a => ok (applyMove u a))

private theorem attacks_iff {u : Position} {ok : Position → Bool} :
    attacks u ok = true ↔
    ∀ a, IsLegalMove u a → a.promotion = none ∧ ok (applyMove u a) = true := by
  have reorder (f : Move → Bool) (a : Move) :
      a ∈ (fastLegalMoves u).filter f ++ (fastLegalMoves u).filter (fun m => !f m) ↔
      IsLegalMove u a := by
    cases e : f a <;> simp [List.mem_append, List.mem_filter, e, mem_fastLegalMoves_iff]
  simp only [attacks, Bool.and_eq_true, List.all_eq_true, reorder,
    mem_fastLegalMoves_iff, Option.isNone_iff_eq_none]
  exact ⟨fun ⟨h,k⟩ a m => ⟨h a m,k a m⟩,
    fun h => ⟨fun a m => (h a m).1, fun a m => (h a m).2⟩⟩

def covers (u : Position) : Bool :=
  attacks u fun r => far r.board 5 || (fastLegalMoves r).isEmpty || prevent r

def twice (p : Position) : Bool :=
  p.sideToMove == .black &&
  (fastLegalMoves p).any fun d =>
    let u := applyMove p d
    far u.board || covers u

private theorem freeOne (turn : p.sideToMove = .black) (early : Behind p.board 5)
    (can : ∃ d, IsLegalMove p d) : CanPrevent p := by
  obtain ⟨m,leg⟩ := can
  have back := preserved turn leg early
  have other : (applyMove p m).sideToMove = .white := by
    simp [applyMove,turn,Color.opponent]
  exact ⟨m,leg,fun _ last => (advance (by decide) (by decide) other last back).1⟩

private theorem twoFrom {d : Move} (turn : p.sideToMove = .black)
    (early : Behind (applyMove p d).board 4) :
    ∀ a, IsLegalMove (applyMove p d) a →
      a.promotion = none ∧
      ((∃ m, IsLegalMove (applyMove (applyMove p d) a) m) →
        CanPrevent (applyMove (applyMove p d) a)) := by
  intro a play
  have white : (applyMove p d).sideToMove = .white := by simp [applyMove,turn,Color.opponent]
  obtain ⟨one,two⟩ := advance (by decide) (by decide) white play early
  have black : (applyMove (applyMove p d) a).sideToMove = .black := by
    simp [applyMove,turn,Color.opponent]
  exact ⟨one,freeOne black two⟩

theorem sound (ok : twice p = true) : Twice p := by
  simp only [twice, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    mem_fastLegalMoves_iff, Bool.or_eq_true] at ok
  obtain ⟨turn,d,leg,pass⟩ := ok
  refine ⟨d,leg,?_⟩
  obtain easy | search := pass
  · exact twoFrom turn (behind easy)
  · intro a play
    obtain ⟨promo,rest⟩ := attacks_iff.mp search a play
    refine ⟨promo,?_⟩
    intro moveExists
    simp only [Bool.or_eq_true] at rest
    rcases rest with (far | empty) | verified
    · have black : (applyMove (applyMove p d) a).sideToMove = .black := by
        simp [applyMove,turn,Color.opponent]
      exact freeOne black (behind far) moveExists
    · obtain ⟨m,can⟩ := moveExists
      have mem := (mem_fastLegalMoves_iff _ _).mpr can
      rw [List.isEmpty_iff.mp empty] at mem
      contradiction
    · exact prevent_iff.mp verified

private theorem reflected {finish : Position → Prop}
    (flip : ∀ {r}, finish r → finish (pos r)) (h : another finish p) :
    another finish (pos p) := by
  obtain ⟨d,leg,ok⟩ := h
  refine ⟨move d, legal.mpr leg, ?_⟩
  rw [apply_move]
  intro a play
  have legalA : IsLegalMove (applyMove p d) (move a) := legal.mp (by simpa using play)
  obtain ⟨promo,after⟩ := ok _ legalA
  refine ⟨promo,?_⟩
  have eq : applyMove (pos (applyMove p d)) a = pos (applyMove (applyMove p d) (move a)) := by
    rw [← apply_move _ (move a), move_move]
  rw [eq]
  rintro ⟨m,can⟩
  exact flip (after ⟨move m, legal.mp (by simpa using can)⟩)

private theorem congruent {finish : Position → Prop}
    (eq : positionKey p = positionKey q) (ok : another finish p) : another finish q := by
  obtain ⟨d,leg,after⟩ := ok
  refine ⟨d,(isLegalMove_iff_of_positionKey_eq eq d).mp leg,?_⟩
  rw [← applyMove_eq_of_positionKey_eq eq]
  exact after

theorem reflectTwice (h : Twice p) : Twice (pos p) :=
  reflected mirror h

theorem sameTwice (eq : positionKey p = positionKey q) (ok : Twice p) : Twice q :=
  congruent eq ok

theorem bothTwice {e : Entry} {a : Move} {ms : List Move}
    (fresh : Reuse.pair e a ms = true) (pass : twice e.position = true) :
    Twice (endOf (directLine 4 a ms)).position ∧ Twice (endOf (splitLine 4 a ms)).position := by
  have paired := Reuse.paired fresh
  simp only [pairOK, Bool.and_eq_true, sameKey_iff] at paired
  refine ⟨sameTwice paired.1.1.1.1.2.symm (sound pass), ?_⟩
  simpa only [pos_pos] using reflectTwice (sameTwice paired.2.symm (sound pass))

private theorem freeTwo (turn : p.sideToMove = .black) (early : Behind p.board 4)
    (can : ∃ d, IsLegalMove p d) : Twice p := by
  obtain ⟨d,leg⟩ := can
  exact ⟨d,leg,twoFrom turn (preserved turn leg early)⟩

def three (p : Position) : Bool :=
  p.sideToMove == .black && (fastLegalMoves p).any fun d =>
    let u := applyMove p d
    far u.board 3 || attacks u fun r =>
      far r.board || (fastLegalMoves r).isEmpty || twice r

theorem three_sound (ok : three p = true) : Three p := by
  simp only [three, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    mem_fastLegalMoves_iff, Bool.or_eq_true, attacks_iff] at ok
  obtain ⟨turn,d,leg,pass⟩ := ok
  refine ⟨d,leg,?_⟩
  intro a play
  have white : (applyMove p d).sideToMove = .white := by simp [applyMove,turn,Color.opponent]
  have black : (applyMove (applyMove p d) a).sideToMove = .black := by
    simp [applyMove,turn,Color.opponent]
  obtain easy | test := pass
  · obtain ⟨n,h⟩ := advance (by decide) (by decide) white play (behind easy)
    exact ⟨n,freeTwo black h⟩
  obtain ⟨one,safe⟩ := test a play
  refine ⟨one,?_⟩
  intro moveExists
  rcases safe with (far | empty) | checked
  · exact freeTwo black (behind far) moveExists
  · obtain ⟨m,can⟩ := moveExists
    have mem := (mem_fastLegalMoves_iff _ _).mpr can
    rw [List.isEmpty_iff.mp empty] at mem
    contradiction
  exact sound checked

theorem reflectThree (h : Three p) : Three (pos p) :=
  reflected reflectTwice h

theorem sameThree (eq : positionKey p = positionKey q) (ok : Three p) : Three q :=
  congruent eq ok

theorem bothThree {e : Entry} {a : Move} {ms : List Move}
    (fresh : Reuse.pair e a ms = true) (pass : three e.position = true) :
    Three (endOf (directLine 4 a ms)).position ∧ Three (endOf (splitLine 4 a ms)).position := by
  have paired := Reuse.paired fresh
  simp only [pairOK, Bool.and_eq_true, sameKey_iff] at paired
  refine ⟨sameThree paired.1.1.1.1.2.symm (three_sound pass), ?_⟩
  simpa only [pos_pos] using reflectThree (sameThree paired.2.symm (three_sound pass))

end SolveChess.Reflect.Split.Develop.Intercept
