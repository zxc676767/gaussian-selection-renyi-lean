import Cut18Step

/-! Exact effect of truncating the order integral. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n k j : ℕ} [NeZero n] {w B : ℝ}

theorem cut18_truncate [NeZero k] (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) (hB : 0 ≤ B) :
    orbit12Quadrature n k w B = min B (orbit12Cut n k w - 1) := by
  have hh := (orbit12_cut_bounds (NeZero.pos k) hn hw.2).1
  have hS : {t : ℝ | t ∈ Ioo 0 B ∧
      orbit12Inverse false k (1+t) w < orbit12Inverse false n (1+t) w} =
      Ioo 0 (min B (orbit12Cut n k w - 1)) := by
    ext t
    constructor
    · rintro ⟨ht,he⟩
      have h := (orbit12_low_strict (lt_add_of_pos_right _ ht.1) hn hw).mp he
      exact ⟨ht.1,lt_min ht.2 (by linarith only [h])⟩
    intro ht
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht.2
    exact ⟨⟨ht.1,h₁⟩,(orbit12_low_strict (lt_add_of_pos_right _ ht.1)
      hn hw).mpr (by linarith only [h₂])⟩
  rw [orbit12Quadrature,hS,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo 0 (min B (orbit12Cut n k w-1)))).toReal * 1 = _
  rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal
    (le_min hB (sub_nonneg.mpr hh)),mul_one]

def Cut18ExactIntegral (B : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ) [NeZero k], 2 ≤ k → k < n →
    ∀ w ∈ Icc 0 (orbit11UniformWidth k),
      orbit12Quadrature n k w B = orbit12Cut n k w - 1

theorem cut18_truncate_iff (hB : 0 ≤ B) :
    Cut18ExactIntegral B ↔ Cut18Bounds (1+B) := by
  constructor
  · intro h m inst i hi him z hz
    letI : NeZero i := ⟨by omega⟩
    have he := h m i hi him z hz
    rw [cut18_truncate him.le hz hB,min_eq_right_iff] at he
    linarith only [he]
  intro h m inst i inst' hi him z hz
  exact cut18_integral him.le hz (by linarith only [h m i hi him z hz])

theorem cut18_shortest (hj : 2 ≤ j) (hw : w ∈ Icc 0 (orbit11UniformWidth j))
    (hc : Cut18Bounds (orbit12Cut (j+1) j w)) (hB : 0 ≤ B) :
    Cut18ExactIntegral B ↔ orbit12Cut (j+1) j w - 1 ≤ B := by
  rw [cut18_truncate_iff hB]
  constructor
  · intro h
    linarith only [h (j+1) j hj (Nat.lt_succ_self j) w hw]
  intro h m inst i hi him z hz
  exact (hc m i hi him z hz).trans (by linarith only [h])

end Selection
