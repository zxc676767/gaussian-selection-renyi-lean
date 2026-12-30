import Clip10Base

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_pg {f : ℝ → ℝ} (h : LipschitzWith 1 f) : Pg9 f := by
  apply (Pg9.arg.abs.add (Pg9.cn |f 0|)).mono h.continuous
  intro t
  have ht := h.dist_le_mul t 0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,sub_zero] at ht
  linarith only [abs_sub_abs_le_abs_sub (f t) (f 0),ht]

theorem clip10_mono (a : ℝ) : Monotone (clip10Y a) :=
  fun _ _ h => sub_le_sub_right (max_le_max (sub_le_sub_right h _) le_rfl) _

theorem clip10_lipschitz (a : ℝ) : LipschitzWith 1 (clip10Y a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h (x y : ℝ) (hxy : x ≤ y) : dist (clip10Y a x) (clip10Y a y) ≤ dist x y := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (clip10_mono a hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    unfold clip10Y clip10H
    rcases le_total 0 (y-a) with hy|hy
    · rw [max_eq_left hy]
      linarith only [le_max_left (x-a) 0]
    rw [max_eq_right hy]
    linarith only [hxy,le_max_right (x-a) 0]
  simp only [NNReal.coe_one,one_mul]
  rcases le_total x y with hh|hh
  · exact h x y hh
  rw [dist_comm,dist_comm x y]
  exact h y x hh

theorem clip10_hpg (a : ℝ) : Pg9 (clip10H a) := by
  have he : clip10H a = fun t => clip10Y a t + clip10U a := by
    ext t
    simp [clip10Y]
  rw [he]
  exact (clip10_pg (clip10_lipschitz a)).add (Pg9.cn _)

end Selection
