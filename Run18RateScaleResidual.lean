import Run18RateScaleResult
import Run18RateScaleTransfer
import Run18RateScaleExp
import Run18TailTaylorBounded

/-! Exact leading term of the centering residual on the transition scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratescale18A := exp horizon18Z * ((1/(2*horizon18Z-1))^2/2)

theorem ratescale18_remainder (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (exp (-centerlaw18Q (b i)) - 1 - (-centerlaw18Q (b i))) /
      (b i * ratescale18R (b i))) F (𝓝 ((1/(2*horizon18Z-1))^2/2)) := by
  choose t ht he using fun i => ratescale18_exp (-centerlaw18Q (b i))
  have hh : ∀ᶠ i in F, |t i| ≤ 1 :=
    Eventually.of_forall fun i => by rw [abs_of_pos (ht i).1]; exact (ht i).2.le
  have hz := (centerlaw18_q hb).neg
  rw [neg_zero] at hz
  have hv := ((ratescale18_square hb).div_const 2).mul
    ((Real.continuous_exp.tendsto _).comp (tailtay18_mul_zero hh hz))
  rw [exp_zero,mul_one] at hv
  apply hv.congr'
  filter_upwards with i
  simp only [Function.comp_apply,he i,neg_sq]
  ring

theorem ratescale18_log_center (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => log (b i*centerlaw18K (b i)/horizon18Z) /
      ratescale18R (b i)) F (𝓝 0) := by
  have hp := centerlaw18_z
  have ht := (centerlaw18_center hb).div_const horizon18Z
  rw [div_self hp.ne'] at ht
  have he := (ratescale18_q hb).neg.div_const horizon18Z
  rw [neg_zero,zero_div] at he
  have hz : Tendsto (fun i => (b i * centerlaw18K (b i)/horizon18Z-1) /
      ratescale18R (b i)) F (𝓝 0) := by
    apply he.congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with i hi
    rw [centerlaw18_identity hi,sub_div _ _ horizon18Z,div_self hp.ne']
    ring
  simpa only [log_one,sub_zero] using ratescale18_comp_zero
    (Real.differentiableAt_log (by norm_num : (1:ℝ) ≠ 0)) ht hz

theorem ratescale18_residual (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centererr18A (b i) / (b i * ratescale18R (b i)))
      F (𝓝 ratescale18A) := by
  have ht := ((ratescale18_remainder hb).const_mul (exp horizon18Z)).add
    (ratescale18_log_center hb)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  have hp : 0 < b i := hi
  rw [centererr18_identity hp hk,add_div,mul_div_assoc (exp horizon18Z),
    mul_div_mul_left _ _ hp.ne']

end Selection
