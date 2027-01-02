import Run18CenterErrorResult

/-! Products of a bounded factor and a vanishing term, with all
bounds needed only eventually. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


variable {g a c : ι → ℝ} {M v : ℝ}

theorem tailtay18_mul_zero (hg : ∀ᶠ i in F, |g i| ≤ M) (ha : Tendsto a F (𝓝 0)) :
    Tendsto (fun i => g i*a i) F (𝓝 0) := by
  have hu := ha.abs.const_mul M
  rw [abs_zero,mul_zero] at hu
  have hl := hu.neg
  rw [neg_zero] at hl
  have he : ∀ᶠ i in F, -(M*|a i|) ≤ g i*a i ∧ g i*a i ≤ M*|a i| := by
    filter_upwards [hg] with i hi
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2)

theorem tailtay18_ratio (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, |g i| ≤ M) :
    Tendsto (fun i => g i / centerlaw18K (b i)) F (𝓝 0) := by
  simpa only [div_eq_mul_inv] using
    tailtay18_mul_zero hg (tendsto_inv_atTop_zero.comp (centerlaw18_escape hb))

theorem tailtay18_shift (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => g i / centerlaw18K (b i)) F (𝓝 0)) :
    Tendsto (fun i => (centerlaw18K (b i)+g i) / centerlaw18K (b i)) F (𝓝 1) := by
  have ht := hg.const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  rw [add_div,div_self hi.ne']

end Selection
