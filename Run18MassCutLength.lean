import Run18MassCutPower

/-! One-sided lengths of closed superlevel sets recover each mass uniquely. Using a half-open interval includes the uniform endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

def masscut18L (m : ℕ) (α h : ℝ) :=
  ∫ x, {x ∈ Ioc 0 (masscut18U m) | exp ((1-α)*h) ≤ twoPower 1 m α x}.indicator
    (fun _ => (1:ℝ)) x

def masscut18R (m : ℕ) (α h : ℝ) :=
  1 - ∫ x, {x ∈ Ico (masscut18U m) 1 | exp ((1-α)*h) ≤ twoPower 1 m α x}.indicator
    (fun _ => (1:ℝ)) x

theorem masscut18_left (ha : 1 < α) (hm : 0 < m)
    (hx : a ∈ Icc 0 (masscut18U m)) (he : twoPower 1 m α a = exp ((1-α)*h)) :
    masscut18L m α h = a := by
  have hs : {x ∈ Ioc 0 (masscut18U m) | exp ((1-α)*h) ≤ twoPower 1 m α x} = Ioc 0 a := by
    ext x
    constructor
    · rintro ⟨ht,hu⟩
      exact ⟨ht.1,le_of_not_gt fun hd =>
        (masscut18_anti ha hm hx ⟨ht.1.le,ht.2⟩ hd).not_le (he.trans_le hu)⟩
    intro ht
    have hb := ht.2.trans hx.2
    exact ⟨⟨ht.1,hb⟩,he.symm.trans_le
      ((masscut18_anti ha hm).antitoneOn ⟨ht.1.le,hb⟩ hx ht.2)⟩
  rw [masscut18L,hs,integral_indicator_const _ measurableSet_Ioc,smul_eq_mul]
  change (volume (Ioc 0 a)).toReal * 1 = a
  rw [Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hx.1,mul_one]

theorem masscut18_right (ha : 1 < α) (hm : 0 < m)
    (hx : a ∈ Icc (masscut18U m) 1) (he : twoPower 1 m α a = exp ((1-α)*h)) :
    masscut18R m α h = a := by
  have hs : {x ∈ Ico (masscut18U m) 1 | exp ((1-α)*h) ≤ twoPower 1 m α x} = Ico a 1 := by
    ext x
    constructor
    · rintro ⟨ht,hu⟩
      exact ⟨le_of_not_gt fun hd =>
        (masscut18_mono ha hm ⟨ht.1,ht.2.le⟩ hx hd).not_le (he.trans_le hu),ht.2⟩
    intro ht
    have hb := hx.1.trans ht.1
    exact ⟨⟨hb,ht.2⟩,he.symm.trans_le
      ((masscut18_mono ha hm).monotoneOn hx ⟨hb,ht.2.le⟩ ht.1)⟩
  rw [masscut18R,hs,integral_indicator_const _ measurableSet_Ico,smul_eq_mul]
  change 1 - (volume (Ico a 1)).toReal * 1 = a
  rw [Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2),mul_one,sub_sub_cancel]

end Selection
