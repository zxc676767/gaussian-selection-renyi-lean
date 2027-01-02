import Run18ScoreMeanShift
import Run18ScoreMeanPoint

/-! Average the pointwise estimate using the two exact Gaussian tilts and the actual score moment. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scoremean18_moment (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j) (he : v i-v j = x) (hu : 0 < u) :
    gaussianM p v (-v j) * p j ≤ scoreodds18B x *
      ((exp (u^2/2 + u*scoremean18S x)-1)/u + exp (4-x)) := by
  obtain ⟨hf,hg⟩ := near_first hs.law v (-v j)
  have ht := (lowband18_tilt_mass x u 0).1
  have hc := cross_integrable (-x)
  have hl := (lowband18_tilt_mass x (-2) 1).1
  have hm := integral_mono ((hf.mul_const (p j)).const_mul u)
    ((ht.sub hc).add (hl.const_mul u)) (hs.scoremean18_point hi hj hne he hu)
  simp only [Pi.add_apply] at hm
  rw [integral_mul_left,integral_mul_right,hg,integral_add (ht.sub hc) (hl.const_mul u)] at hm
  simp only [Pi.sub_apply] at hm
  rw [integral_sub ht hc,integral_mul_left] at hm
  have hb : (∫ t, cross (-x) t) = scoreodds18B x := pairWin_eq _
  rw [hb] at hm
  apply le_of_mul_le_mul_left _ hu
  apply hm.trans
  have h1 := scoremean18_shift x hu
  have h2 := mul_le_mul_of_nonneg_left (scoreodds18_mass x) hu.le
  apply le_trans (add_le_add (sub_le_sub h1 (le_refl (scoreodds18B x))) h2)
  exact le_of_eq (by field_simp; ring)

end Selection
