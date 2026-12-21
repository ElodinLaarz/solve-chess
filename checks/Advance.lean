import Book
import SolveChess.Reflect.Exchange

/-! Check the remaining obligations after advancing all twelve replies. -/

namespace SolveChess.Reflect.Split.Develop.AdvanceBook.Sample

set_option maxHeartbeats 120000000
set_option maxRecDepth 36000
set_option Elab.async false

theorem exact_batch : (∀ x ∈ book, x.usable) ↔ Pending book := by
  apply exact_requests
  · simp only [book, List.all_cons, List.all_nil, Bool.and_self,
      ready0, ready1, ready2, ready3, ready4, ready5,
      ready6, ready7, ready8, ready9, ready10, ready11]
  · change [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11].all (accounts book) = true
    simp only [List.all_cons, List.all_nil, Bool.and_self,
      valid0, valid1, valid2, valid3, valid4, valid5,
      valid6, valid7, valid8, valid9, valid10, valid11]

theorem counts : book.length = 12 ∧ (book.flatMap Reply.attacks).length = 387 ∧
    (book.flatMap Reply.wins).length = 26 ∧ (book.flatMap Reply.shared).length = 4 ∧
    (book.flatMap Reply.pending).length = 357 := by decide +kernel

/-- info: 'SolveChess.Reflect.Split.Develop.AdvanceBook.Sample.exact_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms exact_batch

/-- info: 'SolveChess.Reflect.Split.Develop.AdvanceBook.Sample.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts

/-- info: true -/
#guard_msgs in #eval Exchange.test book

end SolveChess.Reflect.Split.Develop.AdvanceBook.Sample
