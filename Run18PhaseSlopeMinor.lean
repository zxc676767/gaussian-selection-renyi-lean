import Run18PhaseChartLocal

/-! A right-side polynomial lower bound at a point gives a quantitative lower bound on the logarithmic derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}

theorem phaseslope18_compare (hf : DifferentiableAt ℝ F u) (hg : HasDerivAt G d u)
    (he : G u = F u) (hu : u < 1) (hl : ∀ v ∈ Ioo u 1, G v ≤ F v) :
    d ≤ deriv F u := by
  apply le_of_tendsto_of_tendsto hg.tendsto_slope_zero_right hf.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hu))] with t ht ht'
  have hp : 0 < t := ht
  have hq : t < 1-u := ht'
  rw [smul_eq_mul,smul_eq_mul,he]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (hl (u+t) ⟨by linarith,by linarith⟩) _) (inv_nonneg.mpr hp.le)

theorem phaseslope18_minor (hf : DifferentiableAt ℝ F u) (hu : 0 < u) (hs : u < 1/8)
    (he : F u = u*(1-u)*w) (hp : 0 < a) (hw : 3*u*a < w)
    (hl : ∀ v ∈ Ioo u 1, v*(1-v)*(w-(v-u)*a) ≤ F v) :
    0 < F u ∧ 1/(3*u) ≤ deriv F u / F u := by
  have ht : u < 1 := by linarith
  have hv : 0 < w := (by positivity : 0 < 3*u*a).trans hw
  have hz : 0 < F u := he.symm ▸ mul_pos (mul_pos hu (sub_pos.mpr ht)) hv
  let G := fun v => v*(1-v)*(w-(v-u)*a)
  have hg : HasDerivAt G ((1-2*u)*w-u*(1-u)*a) u := by
    unfold G
    convert ((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).mul
      ((((hasDerivAt_id' u).sub_const u).mul_const a).const_sub w) using 1
    ring
  have hd := phaseslope18_compare hf hg (by simp [G,he]) ht hl
  refine ⟨hz,(div_le_div_iff₀ (by positivity) hz).mpr ?_⟩
  rw [he,one_mul]
  have hx := mul_le_mul_of_nonneg_right hd hu.le
  have hy := mul_le_mul_of_nonneg_left hw.le hu.le
  have hy' := mul_le_mul_of_nonneg_right hs.le (mul_pos hu hv).le
  have ha : 0 < u^3*a := by positivity
  linarith only [hx,hy,hy',ha,mul_pos hu hv]

end Selection
