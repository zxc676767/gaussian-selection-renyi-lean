import Cert8Data
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! All three tests for every nonterminal row. -/
namespace Selection

theorem cert8_test_nat (j : ℕ) (hj : j < 31) :
    cert8Test (cert8Coeffs j) = true := by
  interval_cases j
  · exact cert8_row_00
  · exact cert8_row_01
  · exact cert8_row_02
  · exact cert8_row_03
  · exact cert8_row_04
  · exact cert8_row_05
  · exact cert8_row_06
  · exact cert8_row_07
  · exact cert8_row_08
  · exact cert8_row_09
  · exact cert8_row_10
  · exact cert8_row_11
  · exact cert8_row_12
  · exact cert8_row_13
  · exact cert8_row_14
  · exact cert8_row_15
  · exact cert8_row_16
  · exact cert8_row_17
  · exact cert8_row_18
  · exact cert8_row_19
  · exact cert8_row_20
  · exact cert8_row_21
  · exact cert8_row_22
  · exact cert8_row_23
  · exact cert8_row_24
  · exact cert8_row_25
  · exact cert8_row_26
  · exact cert8_row_27
  · exact cert8_row_28
  · exact cert8_row_29
  · exact cert8_row_30

theorem cert8_test (i : Fin 31) :
    let xs := cert8Coeffs i.val
    xs.length = 88 ∧ (∀ x ∈ xs, |x| ≤ 10^32) ∧
      cert8Direct (-2) 0 xs = true ∧ cert8Direct 0 1 xs = true ∧ cert8Direct 1 2 xs = true := by
  have h := cert8_test_nat i.val i.isLt
  simp only [cert8Test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hw⟩,h1⟩,h2⟩,h3⟩ := h
  refine ⟨hl,?_,h1,h2,h3⟩
  intro x hx
  have he := Int.ofNat_le.mpr (hw x hx)
  simpa using he

end Selection
