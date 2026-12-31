import Cert8Fixed
import Cert8ScalarCheck
import Cert8Parts0
import Cert8Parts1
import Cert8Parts2
import Cert8Parts3
import Cert8Parts4

/-! The first angular column is closed, including all panel sums and
the actual residual for every nonterminal job. -/
namespace Selection

theorem cert8_stored_valid (k : ℕ) (hk : k < 55) :
    cert8Triple k 0 = cert8Stored k := by
  interval_cases k
  · exact cert8_part_00
  · exact cert8_part_01
  · exact cert8_part_02
  · exact cert8_part_03
  · exact cert8_part_04
  · exact cert8_part_05
  · exact cert8_part_06
  · exact cert8_part_07
  · exact cert8_part_08
  · exact cert8_part_09
  · exact cert8_part_10
  · exact cert8_part_11
  · exact cert8_part_12
  · exact cert8_part_13
  · exact cert8_part_14
  · exact cert8_part_15
  · exact cert8_part_16
  · exact cert8_part_17
  · exact cert8_part_18
  · exact cert8_part_19
  · exact cert8_part_20
  · exact cert8_part_21
  · exact cert8_part_22
  · exact cert8_part_23
  · exact cert8_part_24
  · exact cert8_part_25
  · exact cert8_part_26
  · exact cert8_part_27
  · exact cert8_part_28
  · exact cert8_part_29
  · exact cert8_part_30
  · exact cert8_part_31
  · exact cert8_part_32
  · exact cert8_part_33
  · exact cert8_part_34
  · exact cert8_part_35
  · exact cert8_part_36
  · exact cert8_part_37
  · exact cert8_part_38
  · exact cert8_part_39
  · exact cert8_part_40
  · exact cert8_part_41
  · exact cert8_part_42
  · exact cert8_part_43
  · exact cert8_part_44
  · exact cert8_part_45
  · exact cert8_part_46
  · exact cert8_part_47
  · exact cert8_part_48
  · exact cert8_part_49
  · exact cert8_part_50
  · exact cert8_part_51
  · exact cert8_part_52
  · exact cert8_part_53
  · exact cert8_part_54

theorem cert8_first_column (i : Fin 31) :
    cert8LineTest cert8FixedWeights i ⟨0,by decide⟩ = true :=
  cert8_reuse i ⟨0,by decide⟩ cert8_stored_valid (cert8_first_column_check i)

theorem cert8_first_residual (i : Fin 31) : Cert8TightNode i ⟨0,by decide⟩ :=
  cert8_evaluator i _ (cert8_first_column i)

def Cert8TailCheck (j : Fin 383) : Prop :=
  ∀ i : Fin 31, cert8LineTest cert8FixedWeights i j.succ = true

theorem cert8_coefficients_from_tail (h : ∀ j, Cert8TailCheck j) : zoneCoeff31 := by
  apply cert8_coefficients
  intro i j
  cases j using Fin.cases with
  | zero => exact cert8_first_column i
  | succ j => exact h j i

theorem PriceSolution.two_of_tail_checks {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hc : ∀ j, Cert8TailCheck j) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_31 ha hn (cert8_coefficients_from_tail hc)

end Selection
