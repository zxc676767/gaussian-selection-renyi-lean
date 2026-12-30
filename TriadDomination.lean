import ThresholdTouch
import FisherWeight
import TriadScore

/-! For a three-label support with nonpositive offsets, the equal-offset
law bounds the score from above. Inactive labels need no sign condition. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ}

theorem triad_weight_mono (hn : (positiveSupport p).card = 3)
    (hv : ∀ i, 0 < p i → v i ≤ 0) :
    Monotone (fun t => gaussianK triadLaw 0 t / gaussianK p v t) := by
  have hK (t : ℝ) : 0 < gaussianK p v t :=
    Finset.prod_pos fun _ _ => gaussianPhi_pos _
  have hd (t : ℝ) := (fisher_K_deriv triadLaw 0 t).div (fisher_K_deriv p v t)
    (hK t).ne'
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  have hS : gaussianReverseSum p v t ≤ gaussianReverseSum triadLaw 0 t := by
    have hsup : positiveSupport triadLaw = Finset.univ := by
      ext i
      norm_num [mem_positiveSupport, triadLaw]
    calc
      _ ≤ ∑ _ ∈ positiveSupport p, gaussianOmega t := by
        apply Finset.sum_le_sum
        intro i hi
        exact gaussianOmega_strictAnti.antitone
          ((le_sub_self_iff t).mpr (hv i (mem_positiveSupport.mp hi)))
      _ = _ := by
        simp [gaussianReverseSum, hsup, Finset.sum_const, hn]
  have hT : 0 < gaussianK triadLaw 0 t :=
    Finset.prod_pos fun _ _ => gaussianPhi_pos _
  rw [(hd t).deriv]
  apply div_nonneg _ (sq_nonneg _)
  linarith only [mul_nonneg (mul_pos hT (hK t)).le (sub_nonneg.mpr hS)]

theorem triad_dominance (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hv : ∀ i, 0 < p i → v i ≤ 0) {u : ℝ} (hu : 0 < u) :
    gaussianJ p v u * gaussianJ triadLaw 0 0 ≤
      gaussianJ p v 0 * gaussianJ triadLaw 0 u := by
  let h := fun t => gaussianK triadLaw 0 t / gaussianK p v t
  have hK (t : ℝ) : 0 < gaussianK p v t :=
    Finset.prod_pos fun _ _ => gaussianPhi_pos _
  have heq (s : ℝ) : (fun t => gaussianK p v t * gaussianOmega (t-s) * h t) =
      (fun t => gaussianK triadLaw 0 t * gaussianOmega (t-s)) := by
    funext t
    unfold h
    field_simp [(hK t).ne']
    ring
  have hi (s : ℝ) : Integrable (fun t => gaussianK p v t * gaussianOmega (t-s) * h t) := by
    rw [heq]
    exact gaussianJ_kernel_integrable triadLaw_prob 0 _
  have hr (x y : ℝ) (hxy : x < y) :
      gaussianK p v x * gaussianOmega (x-u) * (gaussianK p v y * gaussianOmega (y-0)) ≤
      gaussianK p v x * gaussianOmega (x-0) * (gaussianK p v y * gaussianOmega (y-u)) := by
    have hr' := omegaRatio_anti (neg_lt_neg hu) hxy
    change gaussianOmega (y + -0) / gaussianOmega (y + -u) <
      gaussianOmega (x + -0) / gaussianOmega (x + -u) at hr'
    simp only [← sub_eq_add_neg, div_lt_div_iff₀ (gaussianOmega_pos _) (gaussianOmega_pos _)] at hr'
    linarith only [mul_le_mul_of_nonneg_left hr'.le (mul_pos (hK x) (hK y)).le]
  have hc := SharpGap.weight_favoured (gaussianJ_kernel_integrable hp v u)
    (gaussianJ_kernel_integrable hp v 0) (hi u) (hi 0) hr (triad_weight_mono hn hv)
  rw [heq u, heq 0] at hc
  exact hc

theorem triad_score_cap_exact (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hv : ∀ i, 0 < p i → v i ≤ 0) :
    gaussianM p v 0 ≤ 9/(4*√π) := by
  let J := gaussianJ p v
  let Q := gaussianJ triadLaw 0
  have hd := (triadJ_first.const_mul (J 0)).sub
    ((gaussianJ_differentiable hp v 0).hasDerivAt.mul_const (Q 0))
  have h0 : 0 ≤ J 0 * (3/(4*√π)) - deriv J 0 * Q 0 := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [smul_eq_mul]
    change 0 ≤ t⁻¹ * ((J 0 * Q (0+t) - J (0+t)*Q 0) - (J 0*Q 0 - J 0*Q 0))
    rw [sub_self,sub_zero,zero_add]
    exact mul_nonneg (inv_nonneg.mpr ht'.le)
      (sub_nonneg.mpr (triad_dominance hp hn hv ht'))
  have he : Q 0 = 1/3 := triad_score_origin (fun _ => by norm_num [triadLaw])
  rw [he] at h0
  rw [gaussianM, neg_zero, div_le_iff₀ (gaussianJ_pos hp v _)]
  change deriv J 0 ≤ 9 / (4*√π) * J 0
  rw [show 9 / (4*√π) = 3 * (3 / (4*√π)) by ring]
  linarith

theorem triad_score_cap (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hv : ∀ i, 0 < p i → v i ≤ 0) : gaussianM p v 0 < 3/2 := by
  apply (triad_score_cap_exact hp hn hv).trans_lt
  rw [div_lt_iff₀ (by positivity)]
  have h : (3:ℝ)/2 < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
  linarith

end Selection
