import Triad11Local

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {s u : ℝ}

theorem triad11_secant_box {F : ℝ → ℝ} (hc : ConvexOn ℝ univ F)
    (hb : ∀ t, |t| ≤ 1/4 → F t ≤ 1.32)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 0.00033) (hu : 0.379 ≤ u)
    (hf : F v ≤ u) (hs : |s| ≤ 0.004) : F s ≤ u+0.01732 := by
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  rcases lt_trichotomy s v with h|h|h
  · have ht : -1/4 < s := by linarith only [hs1]
    have h0 := hc.slope_mono_adjacent (mem_univ _) (mem_univ _) ht h
    rw [div_le_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr h)] at h0
    have h1 : (1.32-u) ≤ 4*(v-(-1/4)) := by linarith only [hu,hv.1]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (ht.trans h))
    linarith only [h0,mul_le_mul_of_nonneg_right (hb (-1/4) (by norm_num [abs_le]))
      (sub_nonneg.mpr h.le),mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr ht.le),
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_right (show v-s ≤ 0.00433 by linarith only [hv.2,hs1])
        (sub_nonneg.mpr (ht.trans h).le)]
  · subst s
    linarith only [hf]
  have ht : s < 1/4 := by linarith only [hs2]
  have h0 := hc.slope_mono_adjacent (mem_univ _) (mem_univ _) h ht
  rw [div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr ht)] at h0
  have h1 : 1.32-u ≤ 4*(1/4-v) := by linarith only [hu,hv.2]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (h.trans ht))
  linarith only [h0,mul_le_mul_of_nonneg_right (hb (1/4) (by norm_num [abs_le]))
    (sub_nonneg.mpr h.le),mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr ht.le),
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (show s-v ≤ 0.00433 by linarith only [hv.1,hs2])
      (sub_nonneg.mpr (h.trans ht).le)]

def triad11Upper (s : ℝ) := exp (3*s^2/2)*(1+3*s^2)

theorem triad11_upper_bound (hs : |s| ≤ 1/4) : triad11Upper s ≤ 1.32 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at h1
  apply le_of_mul_le_mul_left _ (exp_pos (-(3*s^2/2)))
  unfold triad11Upper
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  linarith only [h1,add_one_le_exp (-(3*s^2/2))]

theorem triad11_tiny_exp (hs : |s| ≤ 0.004) :
    exp (3*s^2/2) ∈ Icc 1 (1.00003:ℝ) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at h1
  refine ⟨one_le_exp_iff.mpr (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (exp_pos (-(3*s^2/2)))
  rw [← exp_add,neg_add_cancel,exp_zero]
  linarith only [h1,add_one_le_exp (-(3*s^2/2))]

end Selection
