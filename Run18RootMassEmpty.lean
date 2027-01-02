import Run18RootMassCell

/-! On a nonempty interval with no interior zero the component length is the length of that interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

theorem rootmass18_empty (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hne : ∀ t ∈ Ioo a b, F t ≠ 0) (hx : x ∈ Ioo a b) :
    rootmass18Density F a b x = (b-a)⁻¹ := by
  apply congrArg Inv.inv
  have hs : {y : ℝ | y ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo a b ∧ F y ≠ 0 ∧
      ¬ 0 < orbit11Trim F (min x y) (max x y)} = Ioo a b := by
    ext y
    refine ⟨fun h => h.2.1,fun hy => ⟨orbit11_interior ha hb hy,hy,hne y hy,?_⟩⟩
    intro ht
    have h₁ := lt_min hx.1 hy.1
    have h₂ := max_lt hx.2 hy.2
    obtain ⟨t,ht',he⟩ :=
      (orbit11_hit hc (ha.trans h₁.le) (h₂.le.trans hb)).mp ht
    exact hne t ⟨h₁.trans ht'.1,ht'.2.trans h₂⟩ he
  unfold rootmass18Cell orbit11Length
  rw [hs,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo a b)).toReal * 1 = b-a
  rw [Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (hx.1.trans hx.2).le),mul_one]

end Selection
