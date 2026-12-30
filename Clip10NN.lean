import Clip10Range
import Clip10Moments

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_third_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ clip10Third a := by
  have hi := clip10_int (clip10_hpg a)
  have hj := clip10_int ((clip10_hpg a).pow 2)
  have hk := clip10_int ((clip10_hpg a).pow 3)
  have ht : (∫ t, (4*clip10U a)*(clip10H a t)^2 -
      (4*clip10U a^2)*clip10H a t ∂gaussianReal 0 1) ≤
      ∫ t, (clip10H a t)^3 ∂gaussianReal 0 1 := by
    apply integral_mono ((hj.const_mul _).sub' (hi.const_mul _)) hk
    intro t
    change 4*clip10U a*clip10H a t^2-4*clip10U a^2*clip10H a t ≤ clip10H a t^3
    linarith only [mul_nonneg (show 0 ≤ clip10H a t from le_max_right _ _)
      (sq_nonneg (clip10H a t-2*clip10U a))]
  rw [integral_sub (hj.const_mul _) (hi.const_mul _),integral_mul_left,integral_mul_left,
    clip10_h1,clip10_h2,clip10_h3] at ht
  unfold clip10Third
  linarith only [ht,mul_le_mul_of_nonneg_left (clip10_half ha) (clip10_u_pos a).le]

theorem clip10_zero {f : ℝ → ℝ} (hf : Pg9 f)
    (h : (∫ t, (f t)^2 ∂gaussianReal 0 1) ≤ 0) :
    (∫ t, (f t)^3 ∂gaussianReal 0 1) = 0 := by
  have hn : ∀ t, 0 ≤ (f t)^2 := fun t => sq_nonneg _
  have he := (integral_eq_zero_iff_of_nonneg hn (clip10_int (hf.pow 2))).mp
    (le_antisymm h (integral_nonneg hn))
  have ht : (fun t => (f t)^3) =ᵐ[gaussianReal 0 1] fun _ => (0:ℝ) := by
    filter_upwards [he] with t h
    change (f t)^2 = 0 at h
    rw [pow_succ,h,zero_mul]
  rw [integral_congr_ae ht]
  simp

end Selection
