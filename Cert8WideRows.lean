import Cert8Long
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! A single packed test for every nonterminal row. -/
namespace Selection

theorem cert8_wide_nat (j : ℕ) (hj : j < 31) :
    cert8Wide (cert8Degree j) (cert8Long j) = true := by
  interval_cases j
  · exact cert8_bulk_00
  · exact cert8_bulk_01
  · exact cert8_bulk_02
  · exact cert8_bulk_03
  · exact cert8_bulk_04
  · exact cert8_bulk_05
  · exact cert8_bulk_06
  · exact cert8_bulk_07
  · exact cert8_bulk_08
  · exact cert8_bulk_09
  · exact cert8_bulk_10
  · exact cert8_bulk_11
  · exact cert8_bulk_12
  · exact cert8_bulk_13
  · exact cert8_bulk_14
  · exact cert8_bulk_15
  · exact cert8_bulk_16
  · exact cert8_bulk_17
  · exact cert8_bulk_18
  · exact cert8_bulk_19
  · exact cert8_bulk_20
  · exact cert8_bulk_21
  · exact cert8_bulk_22
  · exact cert8_bulk_23
  · exact cert8_bulk_24
  · exact cert8_bulk_25
  · exact cert8_bulk_26
  · exact cert8_bulk_27
  · exact cert8_bulk_28
  · exact cert8_bulk_29
  · exact cert8_bulk_30

theorem cert8_wide (i : Fin 31) :
    let xs := cert8Long i.val
    let m := cert8Degree i.val
    let B : ℕ := 2^(m+640)
    let u := (B:ℤ)+1
    let z := (cert8Step u ((B:ℤ)-1) xs).1 * u^(m-111)
    xs.length = 112 ∧ (∀ x ∈ xs, |x| ≤ 10^42) ∧
      111 ≤ m ∧ m ≤ 8192 ∧ 0 ≤ z ∧ cert8Bulk B (m+1) z.toNat = true := by
  have h := cert8_wide_nat i.val i.isLt
  simp only [cert8Wide,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hw⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  refine ⟨hl,?_,h1,h2,h3,h4⟩
  intro x hx
  have he := Int.ofNat_le.mpr (hw x hx)
  simpa using he

end Selection
