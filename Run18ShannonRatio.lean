import Run18ShannonGrowth

/-! On the entropy scale the Gaussian density has sharp coefficient √2. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem shannon18_root :
    Tendsto (fun x => √(log (1/bin18H (shannon18P x)) / x^2)) atTop
      (𝓝 (√2/2)) := by
  have h := shannon18_entropy.sqrt
  rwa [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,
    show 1 / √2 = √2 / 2 from (div_eq_div_iff (by positivity) (by norm_num)).mpr
      (by rw [one_mul,Real.mul_self_sqrt (by norm_num)])] at h

def shannon18R (D x : ℝ) :=
  D * bin18G (shannon18P x) /
    (D * √2 * bin18H (shannon18P x) / √(log (1/bin18H (shannon18P x))))

theorem shannon18_reduce {x D : ℝ} (hx : 0 < x) (hd : 0 < D) :
    shannon18R D x =
      shannon18W x/x * √(log (1/bin18H (shannon18P x)) / x^2) /
        (√2 * (shannon18S x / x^2)) := by
  have hw : bin18G (shannon18P x) = shannon18P x * shannon18W x :=
    (bin18_profile _).trans (gaussianPhi_mul_omega _).symm
  have he : shannon18S x * shannon18P x = bin18H (shannon18P x) :=
    div_mul_cancel₀ _ (shannon18_pos x).ne'
  have hp := shannon18_pos x
  have hs := shannon18_spos x
  rw [shannon18R,hw,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hx.le,← he,div_div_eq_mul_div]
  field_simp
  ring_nf

theorem shannon18_quotient {D : ℝ} (hd : 0 < D) :
    Tendsto (shannon18R D) atTop (𝓝 1) := by
  have h := (shannon18_ratio.mul shannon18_root).div
    (shannon18_rate.const_mul (√2)) (by positivity)
  rw [one_mul,← mul_div_assoc,mul_one,div_self (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (shannon18_reduce hx hd).symm

end Selection
