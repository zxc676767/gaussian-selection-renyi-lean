import Orbit11Radius

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

/-- Length of the true part of a predicate on the open unit interval. -/
def orbit11Length (P : ℝ → Prop) : ℝ :=
  ∫ x, {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ P x}.indicator (fun _ => (1:ℝ)) x

theorem orbit11_length_congr {P Q : ℝ → Prop} (he : ∀ x ∈ Ioo (0:ℝ) 1, P x ↔ Q x) :
    orbit11Length P = orbit11Length Q := by
  have hs : {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ P x} = {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ Q x} := by
    ext x
    exact and_congr_right (he x)
  rw [orbit11Length,orbit11Length,hs]

theorem orbit11_length_cut {P : ℝ → Prop} {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, P x ↔ x < r) :
    orbit11Length P = r := by
  have hs : {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ P x} = Ioo 0 r := by
    ext x
    exact ⟨fun h => ⟨h.1.1,(he x h.1).mp h.2⟩,
      fun h => ⟨⟨h.1,h.2.trans hr.2⟩,(he x ⟨h.1,h.2.trans hr.2⟩).mpr h.2⟩⟩
  rw [orbit11Length,hs,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo 0 r)).toReal * 1 = r
  rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hr.1.le,mul_one]

theorem orbit11_length_open {P : ℝ → Prop}
    (ho : IsOpen {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ P x}) :
    0 < orbit11Length P ↔ ∃ x ∈ Ioo (0:ℝ) 1, P x := by
  let S := {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ P x}
  have hf : volume S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (show S ⊆ Ioo (0:ℝ) 1 from fun _ h => h.1)) ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  rw [orbit11Length,integral_indicator_const _ ho.measurableSet,smul_eq_mul]
  change 0 < (volume S).toReal * 1 ↔ S.Nonempty
  rw [mul_one,ENNReal.toReal_pos_iff,and_iff_left hf,ho.measure_pos_iff volume]

theorem orbit11_length_gt {W : ℝ → ℝ} (hc : ContinuousOn W (Ioo 0 1)) (y : ℝ) :
    0 < orbit11Length (fun u => y < W u) ↔ ∃ u ∈ Ioo (0:ℝ) 1, y < W u :=
  orbit11_length_open (hc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)

theorem orbit11_length_lt {W : ℝ → ℝ} (hc : ContinuousOn W (Ioo 0 1)) (y : ℝ) :
    0 < orbit11Length (fun u => W u < y) ↔ ∃ u ∈ Ioo (0:ℝ) 1, W u < y :=
  orbit11_length_open (hc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)

end Selection
