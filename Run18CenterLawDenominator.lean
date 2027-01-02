import Run18CenterLawScale

/-! Positivity, convergence and monotonicity of the normalized mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

theorem centerlaw18_pow_limit (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18R (b i) ^ b i) F (𝓝 (exp (-horizon18Z))) := by
  simp only [centerlaw18_power]
  exact (Real.continuous_exp.tendsto (-horizon18Z)).comp (centerlaw18_center hb).neg

theorem centerlaw18_d (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18D (b i)) F (𝓝 centerlaw18L) := by
  have hl := ((tendsto_nhdsWithin_iff.mp hb).1.const_add 1).sub (centerlaw18_pow_limit hb)
  rw [add_zero] at hl
  exact hl

theorem centerlaw18_d_pos (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, 0 < centerlaw18D (b i) :=
  (centerlaw18_d hb).eventually (lt_mem_nhds centerlaw18_pos)

theorem centerlaw18_mono (hu : 0 < u) (hd : 0 < centerlaw18D u) :
    StrictMono (centerlaw18M u) := by
  intro h g hlt
  have hs := exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hlt hu))
  exact div_lt_div_of_pos_right (sub_lt_sub_left hs 1) (mul_pos hd (centerlaw18_radius u))

end Selection
