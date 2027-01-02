import Run18WinningCost

/-! The coarse exponential estimate already separates the small power
of a trailing mass from one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {x t a z b : ι → ℝ} {A c q : ℝ}

theorem winning18_power {b z : ℝ} (n : ℕ) (hn : 0 < n) (hb : 0 < b)
    (hz : 0 < z) (he : z ≤ exp (-(1/(25*b)))/n) : z^b ≤ exp (-(1/25)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have ht := he.trans (div_le_self (exp_pos _).le hn')
  have hh := Real.log_le_log hz ht
  rw [Real.log_exp] at hh
  rw [Real.rpow_def_of_pos hz]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hh hb.le).trans_eq (by field_simp; ring)

theorem winning18_head (ha : Tendsto a F (𝓝 A)) (hp : 0 < A)
    (hb : Tendsto b F (𝓝 0)) : Tendsto (fun i => (a i)^(b i)) F (𝓝 1) := by
  have hl := ((Real.continuousAt_log hp.ne').tendsto.comp ha).mul hb
  have h := (Real.continuous_exp.tendsto _).comp hl
  rw [mul_zero,Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually (lt_mem_nhds hp)] with i hi
  exact (Real.rpow_def_of_pos hi _).symm

theorem winning18_coarse (hq : q < 1) (hc : 0 < c)
    (ht : Tendsto (fun i => b i*t i) F (𝓝 c))
    (ha : Tendsto (fun i => (a i)^(b i)) F (𝓝 1))
    (hz : ∀ᶠ i in F, (z i)^(b i) ≤ q)
    (he : ∀ᶠ i in F, x i = t i*((a i)^(b i)-(z i)^(b i))) :
    ∀ᶠ i in F, c*(1-q)/2 ≤ b i*x i := by
  have hl := (ht.mul (ha.sub_const q)).eventually
    (le_mem_nhds (half_lt_self (mul_pos hc (sub_pos.mpr hq))))
  filter_upwards [ht.eventually (le_mem_nhds hc),hl,hz,he] with i hi hu hv hw
  rw [hw,← mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) hi)

end Selection
