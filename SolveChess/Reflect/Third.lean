import SolveChess.Reflect.Delay
import SolveChess.Reflect.Twice

/-! # Two checks can buy two turns but no more -/

namespace SolveChess.Reflect.Split.Promotion

open OpeningCertificate Horizon Develop.Intercept

def WithinThree {c : Color} (t : Target) (s : GameState) (f : Strategy c)
    (P : Outcome → Prop) : Prop :=
  ∃ ms : List Move, ms.length ≤ 4 ∧ LegalLine s ms ∧ Permits c f s ms ∧
    Continuations t (ms.foldl stepState s) f P

def Third (c : Color) (t : Target) (ms : List Move) : Prop :=
  let s := endOf ms
  LegalLine initialState ms ∧ ReachableState s ∧ Ongoing s ∧ t.queen ≠ t.rook ∧
    Twice s.position ∧
    ∀ (f : Strategy c) (P : Outcome → Prop), Guarantees c f P s → WithinThree t s f P

variable {c : Color} {t : Target} {ms : List Move} {d a e b : Move}

private theorem prepend {f : Strategy c} {P : Outcome → Prop}
    (side : (endOf ms).position.sideToMove = c)
    (second : Delayed c t (ms ++ [d,a]) e b)
    (game : Guarantees c f P (endOf ms)) (picked : f (endOf ms) = .move d) :
    WithinThree t (endOf ms) f P := by
  have line : LegalLine (endOf ms) [d,a] := suffix second.1
  have permit : Permits c f (endOf ms) [d,a] := by
    refine ⟨fun _ => picked, fun turn => ?_, trivial⟩
    change (endOf ms).position.sideToMove.opponent = c at turn
    exact (Color.self_ne_opponent c (side ▸ turn.symm)).elim
  have next := restrict game line permit
  have eq : endOf (ms ++ [d,a]) = [d,a].foldl stepState (endOf ms) := by simp [endOf]
  obtain ⟨_,_,_,_,_,legal,all⟩ := second
  rw [eq] at legal all
  obtain now | ⟨_,later,rest⟩ := all f P next
  · exact ⟨[d,a],by simp,line,permit,now⟩
  exact ⟨[d,a] ++ [e,b],by simp,line.append legal,permitted_append permit later,rest⟩

theorem third {paths : List (List Move)}
    (first : fast [d,e] c t ms paths = true)
    (left : Delayed c t (ms ++ [d,a]) e b)
    (right : Delayed c t (ms ++ [e,b]) d a)
    (hold : Twice (endOf ms).position) : Third c t ms := by
  have ok := fast_ok first
  have live : ∀ m ∈ [d,e], Ongoing (stepState (endOf ms) m) := by
    intro m mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (suffix left.1).2.1.1
    · exact (suffix right.1).2.1.1
  obtain ⟨line,reach,ongoing,diff,all⟩ := requiredExcept ok live
  refine ⟨line,reach,ongoing,diff,hold,?_⟩
  intro f P game
  obtain ⟨m,mem,pick⟩ | immediate := all f P game
  · have side : (endOf ms).position.sideToMove = c := by
      simp only [checkExcept, Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.1.1.1.1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact prepend side left game pick
    · exact prepend side right game pick
  · exact ⟨[],by simp,trivial,trivial,immediate⟩

/-- The same two moves can be used against every intermediate response. -/
def buysTwo (p : Position) (d e : Move) :=
  let u := applyMove p d
  okMove p d && (fastLegalMoves u).all fun a =>
    let r := applyMove u a
    a.promotion.isNone && okMove r e && Develop.Intercept.stops (applyMove r e)

theorem buys {p : Position} (ok : buysTwo p d e = true) : Twice p := by
  simp only [buysTwo, Bool.and_eq_true, List.all_eq_true, mem_fastLegalMoves_iff,
    Option.isNone_iff_eq_none, stops_iff] at ok
  refine ⟨d,Contact.legal_ok ok.1,?_⟩
  intro m leg
  obtain ⟨⟨promo,reply⟩,safe⟩ := ok.2 m leg
  exact ⟨promo,fun _ => ⟨e,Contact.legal_ok reply,safe⟩⟩

end SolveChess.Reflect.Split.Promotion
