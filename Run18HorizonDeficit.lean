import Run18HorizonSlope

/-! The entropy deficit divided by the product of the order increment
and the entropy tends to one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_delta (hb : Tendsto b F (𝓝[>] 0)) (hf : Tendsto f F (𝓝[>] 0)) :
    Tendsto (fun i => b i*f i/(1+b i)) F (𝓝[>] 0) := by
  obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp hb
  obtain ⟨h1,hq⟩ := tendsto_nhdsWithin_iff.mp hf
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [zero_mul,zero_div] using
      (h0.mul h1).div (h0.const_add 1) (by norm_num)
  filter_upwards [hp,hq] with i hi hj
  exact div_pos (mul_pos (show 0 < b i from hi) (show 0 < f i from hj))
    (add_pos zero_lt_one hi)

theorem horizon18_deficit (hb : Tendsto b F (𝓝[>] 0)) (hf : Tendsto f F (𝓝[>] 0)) :
    Tendsto (fun i => (1-exp ((1-(1+b i))*f i/(1+b i)))/(b i*f i)) F (𝓝 1) := by
  obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp hb
  have hl := (horizon18_neg (horizon18_delta hb hf)).div (h0.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hl
  apply hl.congr'
  filter_upwards [hp] with i hi
  have hh : 0 < b i := hi
  change (1-exp (-(b i*f i/(1+b i))))/(b i*f i/(1+b i))/(1+b i) = _
  rw [show 1-(1+b i) = -b i by ring,neg_mul,neg_div,div_div,
    div_mul_cancel₀ _ (show 1+b i ≠ 0 by positivity)]

end Selection
