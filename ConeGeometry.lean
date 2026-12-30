import FisherHull
import TriadDomination

/-! Both endpoint estimates follow from the concavity of the
log-gap after subtracting a quadratic on the offset hull. -/
noncomputable section
open Real Set
namespace Selection

theorem cone_geometry {n : ℕ} {p v : Fin n → ℝ} {i : Fin n}
    (hp : Law p) (hn : (positiveSupport p).card = 3) (hi : 0 < p i) {x y q : ℝ}
    (hx : 0 < x) (hx' : x ≤ 0.1) (hy : 0 < y) (hv : v i = -(x+y))
    (hv0 : ∀ j, 0 < p j → v j ≤ 0) (ha : 5 ≤ gaussianM p v (x+y))
    (he : logGap (gaussianJ p v) (x+y) - logGap (gaussianJ p v) x = q)
    (hcone : y^2/3 ≤ q) :
    logGap (gaussianJ p v) x ≤ 1.31*x ∧ 2.5*y ≤ q ∧ y*gaussianM p v (x+y) ≤ 2*q := by
  let M := gaussianM p v
  let K := logGap (gaussianJ p v)
  let F := fun t : ℝ => K t - t^2/3
  have hF (t : ℝ) : HasDerivAt F (M t - 2*t/3) t := by
    convert (gaussianLogGap_deriv hp v t).sub (((hasDerivAt_id' t).pow 2).div_const 3) using 1
    norm_num [M]
  have hd (u : ℝ) : HasDerivAt (fun t => M t - 2*t/3) (deriv M u - 2/3) u := by
    simpa only [mul_one] using
      (((gaussianM_smooth hp v).1 u).hasDerivAt.sub
        (((hasDerivAt_id' u).const_mul 2).div_const 3))
  have hc : ConcaveOn ℝ (Iic (x+y)) F := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Iic _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have ht' : t ≤ x+y := mem_Iic.mp (interior_subset ht)
    have h := (gaussianM_fisher hp (by omega) hi (show v i ≤ -t by linarith)).2
    rw [neg_neg,hn] at h
    norm_num at h
    unfold M
    linarith
  have h0 : M 0 < 1.275 := by
    apply (triad_score_cap_exact hp hn hv0).trans_lt
    rw [div_lt_iff₀ (by positivity)]
    have hs : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    linarith
  have hxy : x < x+y := by linarith
  have hu := hc.slope_le_of_hasDerivAt (mem_Iic.mpr (hx.trans hxy).le)
    (mem_Iic.mpr hxy.le) hx (hF 0)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hx)] at hu
  have hl := hc.le_slope_of_hasDerivAt (mem_Iic.mpr hxy.le) right_mem_Iic hxy (hF (x+y))
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hl
  unfold F at hu hl
  have hK : K 0 = 0 := logGap_zero _ (gaussianJ_pos hp v 0)
  rw [hK] at hu
  change K (x+y) - K x = q at he
  change 5 ≤ M (x+y) at ha
  have hlast : y*M (x+y) ≤ 2*q := by linarith only [hl,he,hcone]
  refine ⟨?_,?_,hlast⟩
  · change K x ≤ 1.31*x
    linarith only [hu,hx,mul_le_mul_of_nonneg_right h0.le hx.le,
      mul_le_mul_of_nonneg_right hx' hx.le]
  linarith only [hlast,mul_le_mul_of_nonneg_left ha hy.le]

end Selection

