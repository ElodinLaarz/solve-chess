import SolveChess.Cage

/-! # Repeated contact checks

Black moves one officer. The only replies allowed to White are king
moves on the marked squares. More than one escape can be available.
The rest of the board is quantified over once, for the whole graph.
-/

namespace SolveChess.Cage

open Fast Square

def king : Piece := ⟨.white,.king⟩

structure Arc where
  royal : Square
  src : Square
  dst : Square

def Arc.move (a : Arc) : Move := ⟨a.src, a.dst, none⟩

structure Plan where
  base : Mask
  officer : PieceKind
  arcs : List Arc

def Plan.man (g : Plan) : Piece := ⟨.black,g.officer⟩

def place (p : Piece) (b : Board) (s t : Square) : Board :=
  (b.set s (some king)).set t (some p)

def stage (p : Piece) (X : Mask) (s t : Square) : Mask :=
  (X.put s (some king)).put t (some p)

def Mask.friendly (X : Mask) (u : Square) : Bool :=
  (X u).all fun v => v.any (·.color == .white)

/-- The current king square and both ends of the checking move are
    holes in the fixed part of the board. The officer must give check
    even on a completely filled board, so no move can interpose. -/
def Plan.ready (g : Plan) (a : Arc) : Bool :=
  let X := g.base
  decide (X a.royal = [none]) && decide (X a.src = [none]) &&
  decide (X a.dst = [none]) && decide (a.royal ≠ a.src) &&
  decide (PieceAttacks (stage g.man X a.royal a.src).dense g.man a.src a.dst) &&
  decide (PieceAttacks filled g.man a.dst a.royal) &&
  (stage g.man X a.royal a.dst).outOfCheck .black &&
  X.safe .white a.dst

def Plan.escape (g : Plan) (a : Arc) (u : Square) : Bool :=
  (g.arcs.any fun d => d.royal == u && d.src == a.dst) ||
    (g.base.put a.dst (some g.man)).friendly u ||
    ((g.base.put a.dst (some g.man)).put u (some king)).guarded .black u

def Plan.check (g : Plan) : Bool :=
  decide (g.officer ≠ .king) && decide (g.officer ≠ .pawn) &&
    (Square.all.all fun s => !(g.base s).contains (some king)) &&
    g.arcs.all fun a => g.ready a && (kingSquares a.royal).all (g.escape a)

variable {g : Plan} {b : Board} {a : Arc} {p : Position} {m : Move}

private theorem parts (ok : g.check = true) (mem : a ∈ g.arcs) :
    g.officer ≠ .king ∧ g.officer ≠ .pawn ∧
    (∀ s, some king ∉ g.base s) ∧ g.ready a = true ∧
    ∀ u ∈ kingSquares a.royal, g.escape a u = true := by
  simp only [Plan.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, fun s => ok.1.2 s (Square.mem_all s), ok.2 _ mem⟩

theorem checkMove (ok : g.check = true) (mem : a ∈ g.arcs) (fit : Fits g.base b)
    (side : p.sideToMove = .black) (board : p.board = place g.man b a.royal a.src) :
    IsLegalMove p a.move ∧
    (applyMove p a.move).board = place g.man b a.royal a.dst ∧
    (applyMove p a.move).enPassant = none := by
  obtain ⟨nk, np, _, ready, _⟩ := parts ok mem
  simp only [Plan.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨⟨⟨⟨_, origin⟩, dest⟩, diff⟩, hit⟩, contact⟩, safe⟩, _⟩ := ready
  have src : p.board a.move.fromSq = some g.man := by simp [board, place, Arc.move]
  have dst : p.board a.move.toSq = none := by
    simp [board, place, Arc.move, hit.1.symm, contact.1, fit.only dest]
  have change : (applyMove p a.move).board = place g.man b a.royal a.dst := by
    change applyBoard _ _ = _
    rw [applyBoard_normal src (by simp [Plan.man, nk]) (by simp [Plan.man, np])]
    rw [board]
    apply Board.ext
    intro u
    by_cases h : u = a.src
    · simp [h, place, Arc.move, hit.1, diff.symm, fit.only origin, Plan.man]
    simp [place, Arc.move, Board.set, h, Plan.man]
  refine ⟨⟨(pseudo_iff_attacks src side.symm nk np).mpr ⟨rfl, ?_, ?_⟩, ?_⟩, change, ?_⟩
  · simp [targetOK, dst]
  · have covered : Fits (stage g.man g.base a.royal a.src) p.board := by
      rw [board]
      exact (fit.put _ _).put _ _
    apply attack _ hit
    intro u h
    by_cases yes : stage g.man g.base a.royal a.src u = [none]
    · exact covered.only yes
    simp [Mask.dense, yes, filled] at h
  · rw [change, side]
    exact ((fit.put _ _).put _ _).outOfCheck safe
  simp [applyMove, src, Plan.man, np]

/-- A check which does not depend on a clear intermediate square
    survives any move that leaves both its endpoints intact. -/
private theorem royalMove (ok : g.check = true) (mem : a ∈ g.arcs) (fit : Fits g.base b)
    (side : p.sideToMove = .white) (ep : p.enPassant = none)
    (board : p.board = place g.man b a.royal a.dst) (leg : IsLegalMove p m) :
    m.fromSq = a.royal ∧ m.toSq ∈ kingSquares a.royal ∧
    (applyMove p m).board = (b.set a.dst (some g.man)).set m.toSq (some king) := by
  obtain ⟨_, _, unique, ready, _⟩ := parts ok mem
  simp only [Plan.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨⟨⟨⟨vacant, _⟩, _⟩, _⟩, _⟩, contact⟩, _⟩, free⟩ := ready
  have atK : p.board a.royal = some king := by simp [board, place, contact.1.symm]
  have atQ : p.board a.dst = some g.man := by simp [board, place]
  have check {z : Board} (h : z a.dst = some g.man) : IsAttacked z .black a.royal :=
    ⟨a.dst, by rw [h]; exact ⟨rfl, anywhere contact⟩⟩
  obtain ⟨k, src⟩ := Shelter.source side leg
  have fromQ : a.dst ≠ m.fromSq := by
    intro eq
    rw [← eq, atQ] at src
    simp [Plan.man] at src
  have staticPiece (ne : m.fromSq ≠ a.royal) :
      b m.fromSq = some ⟨.white,k⟩ := by
    simpa only [board, place, Board.set_ne _ _ fromQ.symm, Board.set_ne _ _ ne] using src
  have normal : ¬IsCastleMove p m := by
    intro castle
    obtain ⟨_, h⟩ := castle
    rw [side] at h
    rcases h with ⟨rights, home, _, _, _, safe, _⟩ | ⟨rights, home, _, _, _, _, safe, _⟩
    all_goals
      have kingAt : p.board e1 = some king := by
        simp only [effectiveCastling, decide_eq_true_eq] at rights
        simp only [king]
        grind
      have eq : a.royal = e1 := by
        apply Classical.byContradiction
        intro ne
        have step := staticPiece (by rw [home]; exact Ne.symm ne)
        rw [home] at src step
        exact unique e1 (by rw [← step.trans (src.symm.trans kingAt)]; exact fit e1)
      exact safe (eq ▸ check atQ)
  have moved : m.fromSq = a.royal := by
    apply Classical.byContradiction
    intro ne
    have still : a.royal ≠ m.toSq := by
      intro eq
      have dest := leg.1.2.1
      simp [← eq, atK, king] at dest
    have stays : a.dst ≠ m.toSq := by
      intro eq
      apply fit.safe free
      refine ⟨m.fromSq, ?_⟩
      rw [staticPiece ne]
      have hit := (Shelter.capture side leg src (by simp [← eq, atQ])).1
      rw [← eq] at hit
      refine ⟨rfl, attack ?_ hit⟩
      intro u hole
      by_cases x : u = a.dst
      · simp [x, atQ] at hole
      by_cases y : u = a.royal
      · simp [y, atK] at hole
      simpa [board, place, x, y] using hole
    apply leg.2
    rw [Shelter.ordinary side ep leg src normal, side]
    exact ⟨a.royal, by simp [still, Ne.symm ne, atK, king], check (by simp [stays, fromQ, atQ])⟩
  have royal : p.board m.fromSq = some ⟨.white,.king⟩ := moved.symm ▸ atK
  obtain ⟨promo, near, _⟩ := ((pseudo_king_iff royal side.symm rfl).mp leg.1).resolve_right normal
  refine ⟨moved, moved ▸ near, ?_⟩
  rw [Shelter.ordinary side ep leg royal normal, board, moved]
  apply Board.ext
  intro u
  simp only [place, Board.set, Shelter.arrival, promo, king]
  by_cases eq : u = a.royal
  · simp [eq, contact.1.symm, fit.only vacant]
  simp [eq]

/-- A legal escape must lead to another row of the plan. -/
theorem returns (ok : g.check = true) (mem : a ∈ g.arcs) (fit : Fits g.base b)
    (side : p.sideToMove = .white) (ep : p.enPassant = none)
    (board : p.board = place g.man b a.royal a.dst) (leg : IsLegalMove p m) :
    ∃ d ∈ g.arcs, (applyMove p m).board = place g.man b d.royal d.src := by
  obtain ⟨_, near, stayed⟩ := royalMove ok mem fit side ep board leg
  obtain ⟨_, _, _, _, escapes⟩ := parts ok mem
  have h := escapes _ near
  simp only [Plan.escape, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have post := fit.put a.dst (some g.man)
  rcases h with (⟨d, found, u, t⟩ | own) | guarded
  · refine ⟨d, found, ?_⟩
    have ne : m.toSq ≠ a.dst := by
      have good := (parts ok found).2.2.2.1
      simp only [Plan.ready, Bool.and_eq_true, decide_eq_true_eq, u, t] at good
      exact good.1.1.1.1.2
    rw [stayed, u, t]
    apply Board.ext
    intro s
    by_cases eq : s = m.toSq
    · simp [eq, place, ne]
    simp [place, Board.set, eq]
  · have atDst : p.board m.toSq = b.set a.dst (some g.man) m.toSq := by
      simp [board, place, Board.set, (mem_kingSquares.mp near).1.symm]
    have occupied := List.all_eq_true.mp own _ (post m.toSq)
    rw [← atDst] at occupied
    have target := leg.1.2.1
    cases h : p.board m.toSq <;> simp [h, side, Color.opponent] at occupied target
    grind
  · apply False.elim
    apply leg.2
    rw [side, stayed]
    exact ⟨m.toSq, by simp [king], (post.put _ _).guarded guarded⟩

def strip (z : Board) (a : Arc) : Board :=
  (z.set a.royal none).set a.src none

def Plan.inside (g : Plan) (z : Board) : Bool :=
  g.arcs.any fun a => z a.royal == some king && z a.src == some g.man &&
    Square.all.all fun s => (g.base s).contains (strip z a s)

theorem inside_iff (ok : g.check = true) {z : Board} :
    g.inside z = true ↔ ∃ a ∈ g.arcs, ∃ b, Fits g.base b ∧ z = place g.man b a.royal a.src := by
  simp only [Plan.inside, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨a, mem, ⟨k, q⟩, fits⟩
    refine ⟨a, mem, strip z a, fun s => fits s (Square.mem_all s), ?_⟩
    apply Board.ext
    intro s
    simp only [place, strip, Board.set]
    split <;> grind
  rintro ⟨a, mem, b, fit, rfl⟩
  have good := (parts ok mem).2.2.2.1
  simp only [Plan.ready, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨u, v⟩, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩ := good
  refine ⟨a, mem, by simp [place, ne], ?_⟩
  have clean : strip (place g.man b a.royal a.src) a = b := by
    apply Board.ext
    intro s
    simp only [strip, place, Board.set]
    have h := fit.only u
    have t := fit.only v
    split <;> grind
  rw [clean]
  exact fun s _ => fit s

theorem step (ok : g.check = true) (side : p.sideToMove = .black)
    (inside : g.inside p.board = true) :
    ∃ m, IsLegalMove p m ∧ ∀ d, IsLegalMove (applyMove p m) d →
      g.inside (applyMove (applyMove p m) d).board = true := by
  obtain ⟨a, mem, b, fit, board⟩ := (inside_iff ok).mp inside
  obtain ⟨leg, after, ep⟩ := checkMove ok mem fit side board
  refine ⟨a.move, leg, fun d legal => ?_⟩
  obtain ⟨a', h, board'⟩ := returns ok mem fit (by simp [applyMove, side, Color.opponent])
    ep after legal
  exact (inside_iff ok).mpr ⟨a', h, b, fit, board'⟩

end SolveChess.Cage
