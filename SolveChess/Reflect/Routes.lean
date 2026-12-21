import SolveChess.Reflect.Bounds
import SolveChess.Horizon.Join
import SolveChess.Contact.Policy

/-! # Answer every first move with one double pawn push

For a fixed file, Black plays the double push immediately. White
moves the corresponding pawn one square, waits for Black's first
move and advances the same pawn one more square. The two sets of
positions now agree under reflection, up to an unusable en passant
target. Both clocks have just reset.
-/

namespace SolveChess.Reflect.Split

open Bounds Frozen Horizon OpeningCertificate

def one (f : Fin 8) : Move := ⟨⟨f, 1⟩, ⟨f, 2⟩, none⟩
def two (f : Fin 8) : Move := ⟨⟨f, 2⟩, ⟨f, 3⟩, none⟩
def jump (f : Fin 8) : Move := ⟨⟨f, 6⟩, ⟨f, 4⟩, none⟩

def black (f : Fin 8) (_ : Position) := jump f
def white (f : Fin 8) (p : Position) :=
  if (p.board ⟨f, 1⟩).isSome then one f else two f

def single (f : Fin 8) := applyMove initialPosition (one f)
def direct (f : Fin 8) (m : Move) := applyMove (applyMove initialPosition m) (jump f)
def delayed (f : Fin 8) (a : Move) := applyMove (applyMove (single f) a) (two f)

def routes (f : Fin 8) : Bool :=
  okMove initialPosition (one f) && white f initialPosition == one f &&
  (fastLegalMoves initialPosition).all (fun m =>
    okMove (applyMove initialPosition m) (jump f) &&
    okMove (single f) (move m)) &&
  (fastLegalMoves (single f)).all (fun a =>
    okMove initialPosition (move a) &&
    white f (applyMove (single f) a) == two f &&
    okMove (applyMove (single f) a) (two f) &&
    sameKey (positionKey (pos (delayed f a))) (positionKey (direct f (move a))))

set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option Elab.async false

theorem routes_ok (f : Fin 8) : routes f = true := by
  have all : ∀ i : Fin 8, routes i = true := by decide +kernel
  exact all f

variable {f : Fin 8} {m a : Move}

theorem first (f : Fin 8) :
    IsLegalMove initialPosition (one f) ∧ white f initialPosition = one f := by
  have h := routes_ok f
  simp only [routes, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨Contact.legal_ok h.1.1.1, h.1.1.2⟩

theorem after_first (f : Fin 8) (leg : IsLegalMove initialPosition m) :
    IsLegalMove (applyMove initialPosition m) (jump f) ∧ IsLegalMove (single f) (move m) := by
  have h := routes_ok f
  simp only [routes, Bool.and_eq_true, List.all_eq_true, mem_fastLegalMoves_iff] at h
  exact (h.1.2 _ leg).imp Contact.legal_ok Contact.legal_ok

theorem after_single (leg : IsLegalMove (single f) a) :
    IsLegalMove initialPosition (move a) ∧ white f (applyMove (single f) a) = two f ∧
    IsLegalMove (applyMove (single f) a) (two f) ∧
    positionKey (pos (delayed f a)) = positionKey (direct f (move a)) := by
  have h := routes_ok f
  simp only [routes, Bool.and_eq_true, List.all_eq_true, mem_fastLegalMoves_iff,
    sameKey_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨u, v⟩, w⟩, x⟩ := h.2 _ leg
  exact ⟨Contact.legal_ok u, v, Contact.legal_ok w, x⟩

end SolveChess.Reflect.Split
