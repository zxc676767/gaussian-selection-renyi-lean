import Run18RateScaleBase

/-! Comparison of the order increment and the linear logarithmic displacement with the slower transition scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratescale18_div (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => b i / ratescale18R (b i)) F (𝓝 0) := by
  have ht := (ratescale18_inv hb).pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with i hi
  have hp : 0 < b i := hi
  rw [ratescale18R,div_mul_eq_div_div,div_self hp.ne',one_div,inv_pow]

theorem ratescale18_log (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => b i * ratescale18L (b i) / ratescale18R (b i)) F (𝓝 0) := by
  apply (ratescale18_inv hb).congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (ratescale18_top hb).eventually (eventually_gt_atTop 0)] with i hi hl
  have hp : 0 < b i := hi
  unfold ratescale18R
  field_simp
  ring

theorem ratescale18_shift (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18Q (b i) / (b i * ratescale18L (b i))) F
      (𝓝 (1/(2*horizon18Z-1))) := by
  let A := 4*π*horizon18Z
  have ha : 0 < A := mul_pos (by positivity) centerlaw18_z
  have ht := (((ratescale18_inv hb).const_mul (log A - 1)).const_add 1).div_const
    (2*horizon18Z-1)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (ratescale18_top hb).eventually (eventually_gt_atTop 0)] with i hi hl
  have hp : 0 < b i := hi
  have hd : 0 < 2*horizon18Z-1 := by linarith only [horizon18_root.1]
  have he : log (A/b i) = log A + ratescale18L (b i) := by
    rw [log_div ha.ne' hp.ne',ratescale18L,one_div,log_inv,sub_eq_add_neg]
  rw [centerlaw18Q,he]
  field_simp
  ring

end Selection
