import Run18ScanScale
import Run18ValueSpeed
import Run18GroupTangent

/-! Scaling limits for the leading-block test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def group18Scale (k : ℝ) := value18L k - barrier18Z k

theorem group18_scale :
    Tendsto (fun k : ℝ => group18Scale k / k) atTop (𝓝 1) := by
  have h := ((value18_gap.div_atTop tendsto_id).const_sub (1:ℝ)).sub scan18_speed
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  change 1-(k-value18L k)/k-barrier18Z k/k = group18Scale k/k
  unfold group18Scale
  field_simp

theorem group18_eventually :
    ∀ᶠ k : ℝ in atTop, 0 < group18Scale k := by
  filter_upwards [eventually_gt_atTop (0:ℝ),group18_scale.eventually
    (lt_mem_nhds zero_lt_one)] with k hk hs
  exact (div_pos_iff_of_pos_right hk).mp hs

theorem group18_factor {ι : Type*} {l : Filter ι} {a k R : ι → ℝ} {L : ℝ}
    (hk : Tendsto k l atTop) (ha : Tendsto a l (𝓝 1))
    (hL : Tendsto (fun j => (a j-1)*k j) l (𝓝 L))
    (hR : Tendsto (fun j => (a j-1)*R j) l (𝓝 0)) :
    Tendsto (fun j => group18Slope (a j) (R j)*group18Scale (k j)) l (𝓝 L) := by
  have he := (hL.mul (group18_scale.comp hk)).div (ha.mul (hR.const_add 1))
    (by norm_num : (1:ℝ)*(1+0) ≠ 0)
  simp only [add_zero,mul_one,div_one] at he
  apply he.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
  change (a j-1)*k j*(group18Scale (k j)/k j)/(a j*(1+(a j-1)*R j)) = _
  rw [mul_assoc, mul_div_cancel₀ _ hj.ne',group18Slope,div_mul_eq_mul_div]

end Selection
