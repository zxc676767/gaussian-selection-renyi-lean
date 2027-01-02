import Run18CenterLawDenominator

/-! The normalized power deficit determines both its magnitude and sign. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

theorem centerlaw18_deficit (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => (1-exp (-(b i*f i)))/centerlaw18R (b i)) F (𝓝 (m*centerlaw18L)) := by
  apply (hm.mul (centerlaw18_d hb)).congr'
  filter_upwards [centerlaw18_d_pos hb] with i hi
  rw [centerlaw18M,mul_comm (centerlaw18D _),← div_div,div_mul_cancel₀ _ hi.ne']

theorem centerlaw18_h_pos (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, 0 < f i := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
    hm.eventually (lt_mem_nhds hp)] with i hi hd hh
  have mono := centerlaw18_mono hi hd
  have hz : centerlaw18M (b i) 0 = 0 := by simp [centerlaw18M]
  exact mono.lt_iff_lt.mp (hz.trans_lt hh)

theorem centerlaw18_exp (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => exp (-(b i*f i))) F (𝓝 1) := by
  have ht := ((centerlaw18_deficit hb hm).mul (centerlaw18_zero hb)).const_sub 1
  rw [mul_zero,sub_zero] at ht
  apply ht.congr
  intro i
  rw [div_mul_cancel₀ _ (centerlaw18_radius _).ne',sub_sub_cancel]

end Selection
