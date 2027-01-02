import Run18CenterLawRatio

/-! The entropy scaling also implies convergence of the original parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

theorem centerlaw18_reverse (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hr : Tendsto (fun i => b i*f i/centerlaw18R (b i)) F (𝓝 (m*centerlaw18L))) :
    Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m) := by
  have hl := hr.eventually (lt_mem_nhds (mul_pos hp centerlaw18_pos))
  have hh : ∀ᶠ i in F, 0 < b i*f i := by
    filter_upwards [hl] with i hi
    exact (div_pos_iff_of_pos_right (centerlaw18_radius _)).mp hi
  have hs : Tendsto (fun i => b i*f i) F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hh⟩
    have ht := hr.mul (centerlaw18_zero hb)
    rw [mul_zero] at ht
    apply ht.congr
    intro i
    exact div_mul_cancel₀ _ (centerlaw18_radius _).ne'
  have ht := ((horizon18_neg hs).mul hr).div (centerlaw18_d hb) centerlaw18_pos.ne'
  rw [one_mul,mul_div_cancel_right₀ _ centerlaw18_pos.ne'] at ht
  apply ht.congr'
  filter_upwards [hh] with i hi
  change (1-exp (-(b i*f i)))/(b i*f i)*(b i*f i/centerlaw18R (b i))/centerlaw18D (b i) = _
  rw [centerlaw18M,← mul_div_assoc,div_mul_cancel₀ _ hi.ne',div_div,mul_comm (centerlaw18R _)]

theorem centerlaw18_iff (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m) ↔
      Tendsto (fun i => b i*f i/centerlaw18R (b i)) F (𝓝 (m*centerlaw18L)) :=
  ⟨centerlaw18_ratio hp hb,centerlaw18_reverse hp hb⟩

end Selection
