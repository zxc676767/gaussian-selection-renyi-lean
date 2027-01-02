import Run18CenterErrorSmall
import Run18CenterErrorIdentity

/-! The centering residual is little-oh of the order increment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

theorem centererr18_exp (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (exp (-centerlaw18Q (b i)) - 1 - (-centerlaw18Q (b i))) / b i)
      F (𝓝 0) := by
  have hv := (tendsto_nhdsWithin_iff.mp hb).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (centererr18_small hb) ?_ ?_
  · filter_upwards [hv] with i hi
    exact div_nonneg (by linarith only [add_one_le_exp (-centerlaw18Q (b i))]) (le_of_lt hi)
  have hh := (centerlaw18_q hb).abs
  rw [abs_zero] at hh
  filter_upwards [hv,hh.eventually (gt_mem_nhds zero_lt_one)] with i hi hs
  have ht : |-centerlaw18Q (b i)| ≤ 1 := by rw [abs_neg]; exact hs.le
  have hm := Real.abs_exp_sub_one_sub_id_le ht
  rw [neg_sq] at hm
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans hm) (le_of_lt hi)

theorem centererr18_residual (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centererr18A (b i) / b i) F (𝓝 0) := by
  have hp := centerlaw18_z
  have hh := (centerlaw18_center hb).div_const horizon18Z
  rw [div_self hp.ne'] at hh
  have ht := ((centererr18_exp hb).const_mul (exp horizon18Z)).add (hh.log one_ne_zero)
  rw [mul_zero,log_one,zero_add] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  have hu : 0 < b i := hi
  rw [centererr18_identity hu hk,add_div,mul_div_assoc (exp horizon18Z),mul_div_cancel_left₀ _ hu.ne']

end Selection
