import ThresholdTurns
import ThresholdForms

noncomputable section
open Real Selection Set
namespace SharpGap

def millDiff (x : ℝ) := ga * wo x * (x^2+2)/(x^3+3*x) + gaussianPhi x - 1

set_option maxHeartbeats 1400000 in
theorem millDiff_d {x : ℝ} (hx : 0 < x) :
    HasDerivAt millDiff (-6 * ga * wo x / (x^3+3*x)^2) x := by
  have hp : 0 < x^3+3*x := by positivity
  convert ((((((wo_d x).const_mul ga).mul (((hasDerivAt_id' x).pow 2).add_const 2)).div
    (((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).const_mul 3)) hp.ne').add
      (phi_d x)).sub_const 1) using 1
  field_simp
  ring

theorem ga_pos : 0 < ga := by unfold ga; positivity

theorem ga_le : ga ≤ 2/5 := by
  unfold ga
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  apply le_sqrt_of_sq_le
  linarith [pi_gt_d4]

theorem millDiff_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ millDiff x := by
  have hf : StrictAntiOn millDiff (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun t ht => (millDiff_d ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(millDiff_d ht').deriv]
    have h := ga_pos
    unfold wo
    apply div_neg_of_neg_of_pos _ (by positivity)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h) (exp_pos _)
  by_contra! h
  let y := max x (1-log (-millDiff x)/2) + 1
  have hxy : x < y := lt_add_of_le_of_pos (le_max_left _ _) (by norm_num)
  have h1 : 2*(-y)+2 < log (-millDiff x) := by
    unfold y
    linarith [le_max_right x (1-log (-millDiff x)/2)]
  have h2 := (gaussianPhi_exp_bound (-y)).trans_lt (exp_lt_exp.mpr h1)
  rw [exp_log (neg_pos.mpr h)] at h2
  have hy := hx.trans hxy
  have h3 := hf (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) hxy
  have h4 : 0 < ga * wo y * (y^2+2)/(y^3+3*y) := by
    have hga := ga_pos
    unfold wo
    positivity
  change ga * wo y * (y^2+2)/(y^3+3*y) + gaussianPhi y - 1 < millDiff x at h3
  linarith [triad_phi_add_neg y]

theorem gaussian_tail_bound {x : ℝ} (hx : 0 < x) :
    1 - gaussianPhi x ≤ ga * wo x * (x^2+2)/(x^3+3*x) := by
  have h := millDiff_nonneg hx
  unfold millDiff at h
  linarith

theorem fo_end : 0 ≤ fo (16/5) := by
  have h := gaussian_tail_bound (x := 16/5) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left ga_le (exp_pos (-((16/5:ℝ)^2)/2)).le
  have h2 := mul_le_of_le_one_left (sub_nonneg.mpr (gaussianPhi_le_one (16/5)))
    (gaussianPhi_le_one (16/5))
  unfold fo zo wo
  unfold wo at h
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < (16/5)^3 + 3*(16/5))] at h
  rw [sub_nonneg, le_div_iff₀ (by norm_num : (0:ℝ) < 1 + 11*(16/5)^2/100)]
  linarith [exp_pos (-((16/5:ℝ)^2)/2)]

theorem go_end : go (16/5) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (gaussianPhi_le_one (16/5)) ga_pos.le
  unfold go zo
  linarith [ga_le]

theorem po_transfer (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hP : 0 < po x) : 0 ≤ po y := by
  unfold po at *
  have h := pos_of_mul_pos_right hP hx.le
  have hz : 0 ≤ zo x := by unfold zo; positivity
  have hzy : zo x ≤ zo y := by unfold zo; nlinarith
  have hl : 1/3 ≤ zo x := by
    by_contra! hn
    linarith [pow_le_pow_left₀ hz hn.le 2,pow_le_pow_left₀ hz hn.le 3]
  refine mul_nonneg (hx.trans hxy).le ?_
  have hp : 0 ≤ (zo y - zo x) * (144/100*(zo y+zo x) - 4104/10000) :=
    mul_nonneg (sub_nonneg.mpr hzy) (by linarith)
  linarith [pow_le_pow_left₀ hz hzy 3]

theorem phi_zero : gaussianPhi 0 = 1/2 := by
  have h := triad_phi_add_neg 0
  rw [neg_zero] at h
  linarith

theorem fo_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 16/5) : 0 ≤ fo x := by
  apply turn_bound fo_d go_d ho_d (fun t => exp_pos _)
    (fun t => div_pos (exp_pos _) (pow_pos (quad_den_pos t) _)) po_transfer _ fo_end _ go_end hx hu
  · norm_num [fo,wo,zo,phi_zero]
  norm_num [go,zo,phi_zero]

theorem gaussian_product_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 16/5) :
    4*gaussianPhi x*gaussianPhi (-x)*(1+zo x) ≤ wo x := by
  rw [← le_div_iff₀ (quad_den_pos x), show gaussianPhi (-x) = 1-gaussianPhi x by
    linarith [triad_phi_add_neg x]]
  exact sub_nonneg.mp (fo_bound hx hu)

end SharpGap

