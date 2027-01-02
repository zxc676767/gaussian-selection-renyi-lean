import Run18OrderQuadOpen

/-! The first integral measures a strict sublevel set. It vanishes exactly at levels at or below the minimum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ}
open scoped Classical

def orderquad18I (F : ℝ × ℝ → ℝ) (x y a c t : ℝ) :=
  ∫ p, (orderquad18L F x y a c t).indicator (fun _ => (1:ℝ)) p

theorem orderquad18_finite (F : ℝ × ℝ → ℝ) (x y a c t : ℝ) :
    volume (orderquad18L F x y a c t) < ⊤ := by
  have hk : IsCompact (orderquad18D x y a c) := isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (fun _ h => h.1)) hk.measure_lt_top

theorem orderquad18_inner (hxy : x < y) (hac : a < c)
    (hf : ContinuousOn F (orderquad18D x y a c)) (t : ℝ) :
    orderquad18I F x y a c t = 0 ↔ t ≤ sInf (F '' orderquad18D x y a c) := by
  have hk : IsCompact (orderquad18D x y a c) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,hm,hl⟩ := hk.exists_sInf_image_eq_and_le
    ⟨(x,a),left_mem_Icc.mpr hxy.le,left_mem_Icc.mpr hac.le⟩ hf
  have hs : orderquad18I F x y a c t = (volume (orderquad18L F x y a c t)).toReal :=
    integral_indicator_one (orderquad18_meas hf t)
  rw [hs,hm]
  constructor
  · intro hz
    by_contra! ht
    have hu : orderquad18L F x y a c t ∈ 𝓝[orderquad18D x y a c] p :=
      inter_mem self_mem_nhdsWithin (show F ⁻¹' Iio t ∈ 𝓝[orderquad18D x y a c] p from (hf p hp) (Iio_mem_nhds ht))
    have hv := orderquad18_open hxy hac hp hu
    exact (ENNReal.toReal_pos_iff.mpr ⟨hv,orderquad18_finite F x y a c t⟩).ne' hz
  intro ht
  have he : orderquad18L F x y a c t = ∅ := by
    apply eq_empty_of_forall_not_mem
    exact fun z hz => not_le_of_gt hz.2 (ht.trans (hl z hz.1))
  simp [he]

end Selection
