import ZoneQTail

/-! Uniform truncation for the three real integrands and any cutoff.
The bounds are valid on an arbitrary measurable integration set. -/
noncomputable section
open Set MeasureTheory
namespace Selection

def ZoneQDom (r f : ℝ → ℝ) : Prop := Integrable f ∧ ∀ t, 0 ≤ f t ∧ f t ≤ zoneQMajor r t

variable {r f : ℝ → ℝ} {y : ℝ}

theorem zoneQ_f_dom (hr : MomentZoneRate r) (hy : |y| ≤ 3) :
    ZoneQDom r (fun t => momentZoneG r t * gaussianOmega (t-y)) := by
  refine ⟨(momentZoneG_kernel hr).2.2 y,?_⟩
  intro t
  have hp := momentZoneG_pos r t
  refine ⟨(mul_pos hp (gaussianOmega_pos _)).le,?_⟩
  have h := gaussianOmega_strictAnti.antitone (sub_le_sub_left
    (show y ≤ 4 by linarith only [(abs_le.mp hy).2]) t)
  exact (mul_le_mul_of_nonneg_left h hp.le).trans
    (le_mul_of_one_le_left (mul_pos hp (gaussianOmega_pos _)).le (by norm_num))

theorem zoneQ_m_dom (hr : MomentZoneRate r) (hy : |y| ≤ 3) :
    ZoneQDom r (fun t => momentZoneG r t * (gaussianOmega (t-y) * millsL (t-y))) := by
  refine ⟨(momentZone_first (momentZoneG_kernel hr) y).1,?_⟩
  intro t
  have hp := momentZoneG_pos r t
  refine ⟨(mul_pos hp (mul_pos (gaussianOmega_pos _) (millsL_pos _))).le,?_⟩
  have h := (momentZone_omegaL (t-y)).trans (gaussianOmega_strictAnti.antitone
    (show t-4 ≤ t-y-1 by linarith only [(abs_le.mp hy).2]))
  exact (mul_le_mul_of_nonneg_left h hp.le).trans
    (le_mul_of_one_le_left (mul_pos hp (gaussianOmega_pos _)).le (by norm_num))

theorem zoneQ_q_dom (hr : MomentZoneRate r) (hy : |y| ≤ 3) :
    ZoneQDom r (fun t => momentZoneG r t * (gaussianOmega (t-y) * millsQ (t-y))) := by
  refine ⟨(momentZone_second (momentZoneG_kernel hr) y).1,?_⟩
  intro t
  have hp := momentZoneG_pos r t
  refine ⟨(mul_pos hp (mul_pos (gaussianOmega_pos _) (millsQ_pos _))).le,?_⟩
  have h := (momentZone_omegaQ (t-y)).trans (mul_le_mul_of_nonneg_left
    (gaussianOmega_strictAnti.antitone (show t-4 ≤ t-y-1 by linarith only [(abs_le.mp hy).2]))
    (by norm_num))
  rw [zoneQMajor,mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left h hp.le

theorem zoneQ_trim_point (hf : ZoneQDom r f) (s : Set ℝ) (t : ℝ) :
    s.indicator f t ≤ (s ∩ Ioc (-10:ℝ) 20).indicator f t +
      ((Iic (-10:ℝ)).indicator (zoneQMajor r) t + (Ioi (20:ℝ)).indicator (zoneQMajor r) t) := by
  have hL : 0 ≤ (Iic (-10:ℝ)).indicator (zoneQMajor r) t :=
    Set.indicator_nonneg (fun t _ => (zoneQMajor_pos r t).le) t
  have hR : 0 ≤ (Ioi (20:ℝ)).indicator (zoneQMajor r) t :=
    Set.indicator_nonneg (fun t _ => (zoneQMajor_pos r t).le) t
  by_cases hs : t ∈ s
  · rw [indicator_of_mem hs]
    by_cases ht : t ∈ Ioc (-10:ℝ) 20
    · rw [indicator_of_mem (show t ∈ s ∩ Ioc (-10:ℝ) 20 from ⟨hs,ht⟩)]
      exact le_add_of_nonneg_right (add_nonneg hL hR)
    rw [indicator_of_not_mem (show t ∉ s ∩ Ioc (-10:ℝ) 20 from fun h => ht h.2),zero_add]
    rcases le_or_gt t (-10:ℝ) with h|h
    · rw [indicator_of_mem (mem_Iic.mpr h)]
      exact (hf.2 t).2.trans (le_add_of_nonneg_right hR)
    have hu : 20 < t := lt_of_not_ge (fun h' => ht ⟨h,h'⟩)
    rw [indicator_of_mem (mem_Ioi.mpr hu)]
    exact (hf.2 t).2.trans (le_add_of_nonneg_left hL)
  rw [indicator_of_not_mem hs,
    indicator_of_not_mem (show t ∉ s ∩ Ioc (-10:ℝ) 20 from fun h => hs h.1),zero_add]
  exact add_nonneg hL hR

theorem zoneQ_trim (hr : MomentZoneRate r) (hf : ZoneQDom r f) {s : Set ℝ}
    (hs : MeasurableSet s) :
    |(∫ t in s ∩ Ioc (-10:ℝ) 20, f t) - (∫ t in s, f t)| < 2/10^54 := by
  have hle : (∫ t in s ∩ Ioc (-10:ℝ) 20, f t) ≤ ∫ t in s, f t :=
    setIntegral_mono_set hf.1.integrableOn (ae_of_all _ fun t => (hf.2 t).1)
      (ae_of_all _ fun _ h => h.1)
  have hT := hf.1.indicator (hs.inter (show MeasurableSet (Ioc (-10:ℝ) 20) from measurableSet_Ioc))
  have hL := (zoneQMajor_int hr).indicator (measurableSet_Iic (a := (-10:ℝ)))
  have hR := (zoneQMajor_int hr).indicator (measurableSet_Ioi (a := (20:ℝ)))
  have hsum : Integrable (fun t => (Iic (-10:ℝ)).indicator (zoneQMajor r) t +
      (Ioi (20:ℝ)).indicator (zoneQMajor r) t) := hL.add hR
  have h := integral_mono (hf.1.indicator hs) (hT.add hsum) (zoneQ_trim_point hf s)
  simp only [Pi.add_apply] at h
  rw [integral_add hT hsum,integral_add hL hR,integral_indicator hs,
    integral_indicator (hs.inter measurableSet_Ioc),integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi] at h
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [h,zoneQ_left_tail hr,zoneQ_right_tail hr]

end Selection
