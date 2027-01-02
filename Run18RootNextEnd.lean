import Run18RootNextHit

/-! When no zero follows the test point, the right endpoint itself is returned. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F g : ℝ → ℝ} {a c x : ℝ}

theorem rootnext18_end (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a)
    (hne : ∀ t ∈ Ioo a 1, F t ≠ 0) (hx : x ∈ Ioo a 1) :
    rootnext18At F x = 1 := by
  have hs : {y : ℝ | y ∈ Ioo (0:ℝ) 1 ∧ ¬ 0 < orbit11Trim F x y} = Ioo 0 1 := by
    ext y
    refine ⟨fun h => h.1,fun hy => ⟨hy,?_⟩⟩
    intro ht
    obtain ⟨t,ht',he⟩ := (orbit11_hit hc (ha.trans hx.1.le) hy.2.le).mp ht
    exact hne t ⟨hx.1.trans ht'.1,ht'.2.trans hy.2⟩ he
  unfold rootnext18At orbit11Length
  rw [hs,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo (0:ℝ) 1)).toReal * 1 = 1
  rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal zero_le_one,mul_one]

end Selection
