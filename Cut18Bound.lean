import Orbit12Integral
import Orbit12Update
import Bound11Closed

/-! Sharp-order quadrature for the support cuts. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

variable {n k d : ℕ} [NeZero n] {α a w B : ℝ}

theorem cut18_cap (hk : 0 < k) (hn : k ≤ n)
    (ha : triadOrder ≤ α) (hw : w ≤ orbit11UniformWidth k)
    {p : Fin n → ℝ} (hp : Orbit12Winner false α w p) :
    (positiveSupport p).card ≤ k := by
  have hα : 1 < α := by linarith only [triad_interval.1,ha]
  obtain ⟨hw',ho⟩ := (orbit12_dual hα).mp hp
  exact orbit12_small_cap hk hn hp.1
    ((gaussian_bound11_extrema ha hp.1 rfl).1.mp ho.2.2) (hw'.trans_le hw)

/-- The inequality is strict even at the right endpoint, by closedness
of the large-support side at every positive order increment. -/
theorem cut18_strict (hk : 0 < k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Cut n k w < triadOrder := by
  by_contra! h
  have ha : 1 < triadOrder := by linarith only [triad_interval.1]
  obtain ⟨p,hp,hc⟩ := (orbit12_cut_big hk hn hw ha).mpr h
  exact (show k < (positiveSupport p).card from hc).not_le
    (cut18_cap hk hn le_rfl hw.2 hp)

theorem cut18_integral [NeZero k] (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (hB : orbit12Cut n k w - 1 ≤ B) :
    orbit12Quadrature n k w B = orbit12Cut n k w - 1 := by
  have hh := (orbit12_cut_bounds (NeZero.pos k) hn hw.2).1
  have hS : {t : ℝ | t ∈ Ioo 0 B ∧
      orbit12Inverse false k (1+t) w < orbit12Inverse false n (1+t) w} =
      Ioo 0 (orbit12Cut n k w - 1) := by
    ext t
    constructor
    · rintro ⟨ht,he⟩
      have h := (orbit12_low_strict (lt_add_of_pos_right _ ht.1) hn hw).mp he
      exact ⟨ht.1,by linarith only [h]⟩
    intro ht
    exact ⟨⟨ht.1,ht.2.trans_le hB⟩,(orbit12_low_strict (lt_add_of_pos_right _ ht.1)
      hn hw).mpr (by linarith only [ht.2])⟩
  rw [orbit12Quadrature,hS,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo 0 (orbit12Cut n k w-1))).toReal * 1 = _
  rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (sub_nonneg.mpr hh),mul_one]

theorem cut18_paper [NeZero k] (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Quadrature n k w (triadOrder-1) = orbit12Cut n k w - 1 :=
  cut18_integral hn hw (sub_le_sub_right (cut18_strict (NeZero.pos k) hn hw).le 1)

end Selection
