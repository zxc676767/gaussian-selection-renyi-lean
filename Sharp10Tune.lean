import Sharp10Moments
import Sharp10Control

/-! A finite-difference enclosure of the tilt avoids both a new
integral and division by the shift being tested. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10Step : ℝ := 1/10^24
def sharp10Dq := (sharp10Cq sharp10Step - sharp10Cq 0)/sharp10Step
def sharp10Kq := sharp9Tune sharp10g (3/(4*√π)) (9/(4*π*√3)) sharp10Dq

theorem sharp10_diff_err : |sharp10Dq - sharp10D 0| ≤ 1/10^23 := by
  have hp : 0 < sharp10Step := by unfold sharp10Step; positivity
  have hu : sharp10Step ≤ 0.01 := by unfold sharp10Step; norm_num
  have h1 := (sharp10_quad (show |sharp10Step| ≤ 3 by rw [abs_of_pos hp]; linarith only [hu])).2.2
  have h2 := (sharp10_quad (show |(0:ℝ)| ≤ 3 by norm_num)).2.2
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sharp10C sharp10D hp
    sharp10C_diff.continuous.continuousOn (fun t _ => (sharp10C_diff t).hasDerivAt)
  rw [sub_zero] at he
  have h := (sharp10D_pair (show |t| ≤ 0.01 by rw [abs_of_pos ht.1]; exact ht.2.le.trans hu)).2.2
  rw [abs_of_pos ht.1] at h
  apply (abs_sub_le _ (sharp10D t) _).trans
  have hs : |sharp10Dq - sharp10D t| ≤ (2/10^50)/sharp10Step := by
    rw [sharp10Dq,he,← sub_div,abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [show sharp10Cq sharp10Step - sharp10Cq 0 - (sharp10C sharp10Step-sharp10C 0) =
      (sharp10Cq sharp10Step-sharp10C sharp10Step)-(sharp10Cq 0-sharp10C 0) by ring]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by norm_num))
  have he' : 2/10^50/sharp10Step + 3*sharp10Step ≤ 1/10^23 := by
    unfold sharp10Step
    norm_num
  linarith only [h,ht.2,hs,he']

theorem sharp10_tilt_err : |sharp10Kq-sharp9Kappa| ≤ 1/10^22 := by
  have hh : sharp9Kappa = sharp9Tune sharp10g (3/(4*√π)) (9/(4*π*√3)) (sharp10D 0) := by
    unfold sharp10D sharp10C sharp10B
    rw [sharp9_P3]
    rfl
  have hb := sharp9_enclosures.2.1.1
  have hp : 0 < 3/(4*√π) := by positivity
  rw [hh,sharp10Kq,sharp9Tune,sharp9Tune,sub_sub_sub_cancel_left,← sub_div,
    abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_sub_comm]
  linarith only [sharp10_diff_err,hb]

theorem sharp10_tilt_box :
    ZoneQBox sharp10Kq sharp9Kappa 1 (1/10^22) := by
  have h := sharp10_tilt_err
  refine ⟨?_,?_,h⟩
  · rw [abs_le] at h ⊢
    constructor <;> linarith only [h.1,h.2,sharp10_k.1,sharp10_k.2]
  rw [abs_le]
  constructor <;> linarith only [sharp10_k.1,sharp10_k.2]

end Selection
