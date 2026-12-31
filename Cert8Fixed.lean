import Cert8CutCheck
import Cert8PanelZero
import Cert8PanelsA
import Cert8PanelsB
import Cert8PanelsC
import Cert8PanelsD
import Cert8PanelsE
import Cert8PanelsF
import Cert8Line

/-! All 21 jump roots and 3520 point roots are certified. What
remains for the original coefficients is one closed integer enclosure
comparison at each pair of a row and an angular node. -/
noncomputable section
namespace Selection

theorem cert8_point_all (i : ℕ) (hi : i < 55) :
    ∀ j : Fin 64, cert8PointTest cert8PointWitness i j = true := by
  interval_cases i
  · exact cert8_point_kernel_00
  · exact cert8_point_kernel_01
  · exact cert8_point_kernel_02
  · exact cert8_point_kernel_03
  · exact cert8_point_kernel_04
  · exact cert8_point_kernel_05
  · exact cert8_point_kernel_06
  · exact cert8_point_kernel_07
  · exact cert8_point_kernel_08
  · exact cert8_point_kernel_09
  · exact cert8_point_kernel_10
  · exact cert8_point_kernel_11
  · exact cert8_point_kernel_12
  · exact cert8_point_kernel_13
  · exact cert8_point_kernel_14
  · exact cert8_point_kernel_15
  · exact cert8_point_kernel_16
  · exact cert8_point_kernel_17
  · exact cert8_point_kernel_18
  · exact cert8_point_kernel_19
  · exact cert8_point_kernel_20
  · exact cert8_point_kernel_21
  · exact cert8_point_kernel_22
  · exact cert8_point_kernel_23
  · exact cert8_point_kernel_24
  · exact cert8_point_kernel_25
  · exact cert8_point_kernel_26
  · exact cert8_point_kernel_27
  · exact cert8_point_kernel_28
  · exact cert8_point_kernel_29
  · exact cert8_point_kernel_30
  · exact cert8_point_kernel_31
  · exact cert8_point_kernel_32
  · exact cert8_point_kernel_33
  · exact cert8_point_kernel_34
  · exact cert8_point_kernel_35
  · exact cert8_point_kernel_36
  · exact cert8_point_kernel_37
  · exact cert8_point_kernel_38
  · exact cert8_point_kernel_39
  · exact cert8_point_kernel_40
  · exact cert8_point_kernel_41
  · exact cert8_point_kernel_42
  · exact cert8_point_kernel_43
  · exact cert8_point_kernel_44
  · exact cert8_point_kernel_45
  · exact cert8_point_kernel_46
  · exact cert8_point_kernel_47
  · exact cert8_point_kernel_48
  · exact cert8_point_kernel_49
  · exact cert8_point_kernel_50
  · exact cert8_point_kernel_51
  · exact cert8_point_kernel_52
  · exact cert8_point_kernel_53
  · exact cert8_point_kernel_54

def cert8FixedWeights : Cert8Weights := cert8Weights cert8CutWitness cert8PointWitness

theorem cert8_weight_spec : Cert8WeightSpec cert8FixedWeights :=
  cert8_weights (fun i _ => cert8_cut_verified i) cert8_point_all

def Cert8IntegerChecks : Prop :=
  ∀ i : Fin 31, ∀ j : Fin 384, cert8LineTest cert8FixedWeights i j = true

theorem cert8_evaluator (i : Fin 31) (j : Fin 384)
    (h : cert8LineTest cert8FixedWeights i j = true) : Cert8TightNode i j :=
  cert8_line_node cert8_weight_spec i j h

theorem cert8_coefficients (h : Cert8IntegerChecks) : zoneCoeff31 :=
  cert8_line_rows cert8_weight_spec h

theorem PriceSolution.two_of_integer_checks {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hc : Cert8IntegerChecks) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_31 ha hn (cert8_coefficients hc)

end Selection
