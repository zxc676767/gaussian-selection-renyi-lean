import Run18RateDilBase

/-! The common scale tends to one with an explicit normalized displacement. The same limit applies to the logarithm of any equivalent scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratedil18_d (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => ratedil18D (b i)) F (𝓝 1) := by
  simpa only [ratedil18D,mul_zero,add_zero] using
    ((ratescale18_zero hb).const_mul ratedil18K).const_add 1

theorem ratedil18_shift (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (ratedil18D (b i)-1) / ratescale18R (b i)) F (𝓝 ratedil18K) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [ratescale18_pos hb] with i hi
  rw [ratedil18D,add_sub_cancel_left,mul_div_cancel_right₀ _ hi.ne']

theorem ratedil18_log (hd : Tendsto g F (𝓝 1))
    (he : Tendsto (fun i => (g i-1) / ratescale18R (b i)) F (𝓝 ratedil18K)) :
    Tendsto (fun i => log (g i) / ratescale18R (b i)) F (𝓝 ratedil18K) := by
  simpa only [log_one,sub_zero,inv_one,mul_one] using
    ratescale18_comp (Real.hasDerivAt_log one_ne_zero) hd he

theorem ratedil18_fix (hb : Tendsto b F (𝓝[>] 0))
    (he : Tendsto (fun i => (g i-1) / ratescale18R (b i)) F (𝓝 ratedil18K)) :
    Tendsto (fun i => (ratedil18D (b i)-g i) / ratescale18R (b i)) F (𝓝 0) := by
  have h := (ratedil18_shift hb).sub he
  rw [sub_self] at h
  exact h.congr' (Eventually.of_forall fun _ => by rw [← sub_div,sub_sub_sub_cancel_right])

end Selection
