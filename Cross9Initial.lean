import Cross9Sign

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection
variable {f g a b : ℝ → ℝ} {x y : ℝ}

theorem cross9_initial (hf : Differentiable ℝ f)
    (ha : Continuous a) (hb : Continuous b)
    (hxy : x < y) (hx : f x = 0) (hp : 0 < a x)
    (hd : ∀ z ∈ Ioc x y, b z*f z < a z*deriv f z) :
    ∃ t ∈ Ioc x y, 0 < f t := by
  let c := (b x+1)/a x
  let u := fun z => 1-c*(z-x)
  have hu (z : ℝ) : HasDerivAt u (-c) z := by
    simpa [u] using ((((hasDerivAt_id' z).sub_const x).const_mul c).const_sub 1)
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun z => (hu z).continuousAt
  have hux : u x = 1 := by simp [u]
  have hxc : u x*b x < c*a x := by
    rw [hux,one_mul,show c*a x=b x+1 from div_mul_cancel₀ _ hp.ne']
    linarith
  have hxc' : ∀ᶠ z in 𝓝 x, u z*b z < c*a z := by
    have hl : Continuous (fun z => c*a z-u z*b z) :=
      (continuous_const.mul ha).sub (huc.mul hb)
    filter_upwards [hl.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hxc))] with z hz
    exact sub_pos.mp hz
  have hN : ∀ᶠ z in 𝓝 x, 0 < a z ∧ 0 < u z ∧ u z*b z < c*a z :=
    (ha.continuousAt.eventually (lt_mem_nhds hp)).and
      ((huc.continuousAt.eventually (lt_mem_nhds (by rw [hux]; norm_num : 0 < u x))).and
        hxc')
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hN
  let t := min y (x+δ/2)
  have hxt : x < t := lt_min hxy (by linarith)
  have hty : t ≤ y := min_le_left _ _
  have ht z (hz : z ∈ Ioc x t) := hδ' (y := z) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
    linarith only [hz.2,show t ≤ x+δ/2 from min_le_right _ _,hδ])
  have hf' : Differentiable ℝ (fun z => u z*f z) :=
    fun z => ((hu z).mul (hf z).hasDerivAt).differentiableAt
  have hpos := cross9_segment hf' hxt (by rw [hx,mul_zero]) (by
    intro z hz hn
    obtain ⟨hz1,hz2,hz3⟩ := ht z hz
    rw [((hu z).mul (hf z).hasDerivAt).deriv]
    have hfz : f z ≤ 0 := nonpos_of_mul_nonpos_right hn hz2
    apply pos_of_mul_pos_right _ hz1.le
    linarith only [mul_le_mul_of_nonpos_right hz3.le hfz,
      mul_lt_mul_of_pos_left (hd z ⟨hz.1,hz.2.trans hty⟩) hz2])
  exact ⟨t,⟨hxt,hty⟩,pos_of_mul_pos_right hpos (ht t ⟨hxt,le_rfl⟩).2.1.le⟩

end Selection
