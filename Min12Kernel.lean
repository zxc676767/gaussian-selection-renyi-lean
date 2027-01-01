import Inter11Ratio

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- The first divided difference of the exponential, away from its removable
singularity. -/
def min12J (t : ℝ) := (exp t-1)/t
def min12J1 (t : ℝ) := ((t-1)*exp t+1)/t^2
def min12K (t : ℝ) := (t^2-2*t+2)*exp t-2
def min12J2 (t : ℝ) := min12K t/t^3
def min12Gap (t : ℝ) := t^3*(exp t/4+1/12)-min12K t

theorem min12_J_deriv {t : ℝ} (ht : t ≠ 0) : HasDerivAt min12J (min12J1 t) t := by
  convert ((hasDerivAt_exp t).sub_const 1).div (hasDerivAt_id' t) ht using 1
  unfold min12J1
  ring

theorem min12_J1_deriv {t : ℝ} (ht : t ≠ 0) : HasDerivAt min12J1 (min12J2 t) t := by
  convert ((((hasDerivAt_id' t).sub_const 1).mul (hasDerivAt_exp t)).add_const 1).div
    ((hasDerivAt_id' t).pow 2) (pow_ne_zero _ ht) using 1
  unfold min12J2 min12K
  norm_num
  field_simp
  ring

theorem min12_K_deriv (t : ℝ) : HasDerivAt min12K (t^2*exp t) t := by
  convert ((((((hasDerivAt_id' t).pow 2).sub
    ((hasDerivAt_id' t).const_mul 2)).add_const 2).mul (hasDerivAt_exp t)).sub_const 2) using 1
  norm_num
  ring

theorem min12_gap_deriv (t : ℝ) :
    HasDerivAt min12Gap (t^2/4*((t-1)*exp t+1)) t := by
  convert ((((hasDerivAt_id' t).pow 3).mul
    (((hasDerivAt_exp t).div_const 4).add_const (1/12))).sub (min12_K_deriv t)) using 1
  norm_num
  ring

theorem min12_J2_interval {t : ℝ} (ht : t ≠ 0) :
    min12J2 t ∈ Icc (0:ℝ) (exp t/4+1/12) := by
  have hm : Monotone min12K := monotone_of_deriv_nonneg
    (fun r => (min12_K_deriv r).differentiableAt)
    (fun r => by rw [(min12_K_deriv r).deriv];positivity)
  have hg : Monotone min12Gap := monotone_of_deriv_nonneg
    (fun r => (min12_gap_deriv r).differentiableAt) (fun r => by
      rw [(min12_gap_deriv r).deriv]
      apply mul_nonneg (by positivity)
      have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
      rw [←exp_add,neg_add_cancel,exp_zero] at hu
      linarith only [hu])
  have hk0 : min12K 0 = 0 := by norm_num [min12K]
  have hg0 : min12Gap 0 = 0 := by norm_num [min12Gap,hk0]
  unfold min12J2
  rcases lt_or_gt_of_ne ht with ht'|ht'
  · have h3 : t^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) ht'
    refine ⟨div_nonneg_of_nonpos ((hm ht'.le).trans_eq hk0) h3.le,?_⟩
    rw [div_le_iff_of_neg h3]
    have hu := (hg ht'.le).trans_eq hg0
    unfold min12Gap at hu
    linarith only [hu]
  refine ⟨div_nonneg (hk0.symm.trans_le (hm ht'.le)) (pow_pos ht' _).le,?_⟩
  rw [div_le_iff₀ (pow_pos ht' _)]
  have hu := hg0.symm.trans_le (hg ht'.le)
  unfold min12Gap at hu
  linarith only [hu]

end Selection
