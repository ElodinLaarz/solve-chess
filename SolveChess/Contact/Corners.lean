import SolveChess.Contact.Trap
import SolveChess.Contact.Counter

/-! # Two histories that cannot be rescued by later changes -/

namespace SolveChess.Contact.Counter

open Square OpeningCertificate

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def whiteRoute : List Move :=
  [⟨g1, h3, none⟩, ⟨e7, e5, none⟩, ⟨b1, c3, none⟩, ⟨d8, f6, none⟩,
   ⟨c3, b5, none⟩, ⟨e8, e7, none⟩, ⟨b5, c7, none⟩, ⟨g7, g5, none⟩,
   ⟨h3, g5, none⟩, ⟨b8, a6, none⟩, ⟨g5, f7, none⟩, ⟨a6, c5, none⟩,
   ⟨c7, a8, none⟩, ⟨c5, e4, none⟩]
def whiteCorner := reached whiteRoute

theorem white_trapped : Trapped .black whiteCorner.position := by
  apply trapped ⟨f6, f2, none⟩ ⟨f6, h4, none⟩ (by decide +kernel)
  decide +kernel

theorem white_live : Ongoing whiteCorner :=
  .of_legalMove (m := ⟨f7, e5, none⟩) (by decide +kernel)
    (live_of_path (ms := [⟨f6, f2, none⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem white_corner_line : LegalLine initialState whiteRoute :=
  legal_to_live (by decide +kernel) (by decide +kernel) white_live.not_deadPosition

def beforeSwitch : List Move :=
  [⟨e2, e4, none⟩, ⟨g8, h6, none⟩, ⟨d1, h5, none⟩, ⟨b8, c6, none⟩,
   ⟨f1, c4, none⟩, ⟨c6, b4, none⟩, ⟨e1, e2, none⟩, ⟨b4, c2, none⟩,
   ⟨c4, f7, none⟩, ⟨h6, f7, none⟩, ⟨h5, h7, none⟩, ⟨c2, a1, none⟩,
   ⟨h7, g6, none⟩, ⟨h8, h2, none⟩, ⟨g1, f3, none⟩, ⟨h2, g2, none⟩,
   ⟨f3, e5, none⟩, ⟨g2, f2, none⟩, ⟨e2, e3, none⟩]
def decision := reached beforeSwitch
def detour : Move := ⟨a1, b3, none⟩
def removal : Move := ⟨e3, f2, none⟩
def target := stepState decision detour
def blackRoute := beforeSwitch ++ [detour, removal]
def blackCorner := reached blackRoute

theorem black_live : Ongoing blackCorner :=
  .of_legalMove (m := ⟨b3, c1, none⟩) (by decide +kernel)
    (live_of_path (ms := [⟨g6, f7, none⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem black_corner_line : LegalLine initialState blackRoute :=
  legal_to_live (by decide +kernel) (by decide +kernel) black_live.not_deadPosition

end SolveChess.Contact.Counter
