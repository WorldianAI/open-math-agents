import OMAReductions.R_oeis_a098034_R1

/-!
# Step H1 of the reduction oeis-a098034.R1: 1111111111131111131111111111175 is insolite with a 5

The decimal digits (least significant first) are 5, 7, then 1's with two 3's. The sum of the
squares of the digits is 119 = 7 * 17 and the product of the squares is
99225 = (5 * 7 * 3 * 3) ^ 2; both divide the number, and the digit 5 occurs.
-/

namespace OMA.A098034Step

open OMA.S_oeis_a098034

lemma digits_eq : Nat.digits 10 1111111111131111131111111111175 =
    [5, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  norm_num

theorem h1 : OMA.R_oeis_a098034_R1.H1 := by
  unfold OMA.R_oeis_a098034_R1.H1
  rw [Set.mem_setOf_eq]
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩
  · unfold sumSqDigits
    rw [digits_eq]
    norm_num
  · unfold prodSqDigits
    rw [digits_eq]
    norm_num
  · rw [digits_eq]
    simp

end OMA.A098034Step

theorem OMA.solution : OMA.R_oeis_a098034_R1.H1 := OMA.A098034Step.h1
