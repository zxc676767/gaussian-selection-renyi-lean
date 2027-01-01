import Gauss15Gradient

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

theorem gauss15_through {f : Space15 → ℂ} (hf : Regular15 tube15 f)
    {p : Space15} (hp : p ∈ tube15) (w : Space15) :
    ContinuousAt (fun z => f (line15 p w z)) 0 := by
  have hc : Continuous (line15 p w) := continuous_const.add (continuous_id.smul continuous_const)
  exact (hf.cont.continuousAt
    (tube15_open.mem_nhds (by rwa [line15_zero] : line15 p w 0 ∈ tube15))).comp hc.continuousAt

theorem gauss15_split (t : ℝ) (h : Gauss15Nonzero) {b : ℂ} (hb : (0,b) ∈ tube15) :
    Split15 (gauss15Arc t b) := by
  have he := gauss15_entries t h
  refine ⟨fun i => gauss15_through (he.u i) hb split15X,
    fun i => gauss15_through (he.g i) hb split15X,
    fun i => gauss15_through (he.d i) hb split15X,
    Eventually.of_forall (gauss15_reflect t b),?_⟩
  let f := fun z => (gauss15Arc t b z).u 0 - (gauss15Arc t b z).u 1
  have hd : HasDerivAt f (gauss15Vel t b-gauss15Vel t b * (-1)) 0 := gauss15_gap t h hb
  have h0 : f 0 = 0 := by
    have h' := gauss15_reflect t b 0
    rw [neg_zero] at h'
    exact sub_eq_zero.mpr (congrArg (fun q => q.u 0) h')
  refine ⟨dslope f 0,continuousAt_dslope_same.mpr hd.differentiableAt,
    Eventually.of_forall (fun z => ?_),?_⟩
  · simpa only [h0,sub_zero,smul_eq_mul] using (sub_smul_dslope f 0 z).symm
  rw [dslope_same,hd.deriv]
  exact gauss15_vel_eq t h hb

theorem gauss15_jets (t : ℝ) (h : Gauss15Nonzero) :
    Jets15 tube15 (gauss15Pack t) := by
  constructor
  · rintro ⟨x,y⟩ hp _ e
    change x = 0 at e
    subst x
    exact gauss15_split t h hp
  · rintro ⟨x,y⟩ hp _ e
    change y = 0 at e
    subst y
    have hb : (0,-x) ∈ tube15 := by
      simpa [tube15] using hp
    simp_rw [gauss15_arc_y]
    exact gauss15_split t h hb
  rintro ⟨x,y⟩ hp _ e
  change x+y = 0 at e
  have ey : y = -x := by linear_combination e
  subst y
  have hb : (0,x) ∈ tube15 := by
    obtain ⟨hx,_,_,hi⟩ := hp
    simp only [tube15,mem_setOf_eq,zero_re,abs_zero,zero_add,zero_im] at *
    refine ⟨by norm_num,hx,hx,?_⟩
    nlinarith [sq_nonneg (-x).im]
  simp_rw [gauss15_arc_z]
  exact gauss15_split t h hb

end Selection