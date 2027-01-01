import D17Swap
import D17Entries
import Gauss15Jets

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

theorem d17_vel_eq (t : ℝ) (h : Gauss15Nonzero) {b : ℂ} (hb : (0,b) ∈ tube15) :
    (d17Arc t b 0).g 0 * (gauss15Vel t b - gauss15Vel t b * (-1)) =
      (d17Arc t b 0).d 0 := by
  have hs : Gauss15Safe 0 b := by
    have hs := gauss15_safeA h (0,b) hb
    change Gauss15Safe 0 (0+b) at hs
    rwa [zero_add] at hs
  have hn : gauss15P 0 b ≠ 0 := by simpa using hs 1 ⟨zero_le_one,le_rfl⟩
  have hv := d17_v_mul t hs
  simp only [d17Arc,line15_zero,d17Pack,zero_add,Matrix.cons_val_zero]
  apply mul_left_cancel₀ hn
  rw [hv]
  rw [d17K,d17_csplit]
  unfold gauss15Vel
  field_simp
  ring

theorem d17_split_jet (t : ℝ) (h : Gauss15Nonzero) {b : ℂ} (hb : (0,b) ∈ tube15) :
    Split15 (d17Arc t b) := by
  have he := d17_entries t h
  refine ⟨fun i => gauss15_through (he.u i) hb split15X,
    fun i => gauss15_through (he.g i) hb split15X,
    fun i => gauss15_through (he.d i) hb split15X,
    Eventually.of_forall (d17_reflect t b),?_⟩
  let f := fun z => (d17Arc t b z).u 0 - (d17Arc t b z).u 1
  have hd : HasDerivAt f (gauss15Vel t b-gauss15Vel t b * (-1)) 0 := gauss15_gap t h hb
  have h0 : f 0 = 0 := by
    have h' := d17_reflect t b 0
    rw [neg_zero] at h'
    exact sub_eq_zero.mpr (congrArg (fun q => q.u 0) h')
  refine ⟨dslope f 0,continuousAt_dslope_same.mpr hd.differentiableAt,
    Eventually.of_forall (fun z => ?_),?_⟩
  · simpa only [h0,sub_zero,smul_eq_mul] using (sub_smul_dslope f 0 z).symm
  rw [dslope_same,hd.deriv]
  exact d17_vel_eq t h hb

theorem d17_jets (t : ℝ) (h : Gauss15Nonzero) :
    Jets15 tube15 (d17Pack t) := by
  constructor
  · rintro ⟨x,y⟩ hp _ e
    change x = 0 at e
    subst x
    exact d17_split_jet t h hp
  · rintro ⟨x,y⟩ hp _ e
    change y = 0 at e
    subst y
    have hb : (0,-x) ∈ tube15 := by
      simpa [tube15] using hp
    simp_rw [d17_arc_y]
    exact d17_split_jet t h hb
  rintro ⟨x,y⟩ hp _ e
  change x+y = 0 at e
  have ey : y = -x := by linear_combination e
  subst y
  have hb : (0,x) ∈ tube15 := by
    obtain ⟨hx,_,_,hi⟩ := hp
    simp only [tube15,mem_setOf_eq,zero_re,abs_zero,zero_add,zero_im] at *
    refine ⟨by norm_num,hx,hx,?_⟩
    nlinarith [sq_nonneg (-x).im]
  simp_rw [d17_arc_z]
  exact d17_split_jet t h hb

end Selection