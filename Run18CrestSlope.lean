import Run18CrestProfile
import Run18CrestDerivative

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_nonneg (hd : 0 ≤ d) : 0 ≤ crest18U d := by
  rcases le_total d (floor18Z/2) with h|h
  · exact (half_pos floor18_z_pos).le.trans (crest18_root ⟨hd,h⟩).bounds.1
  rw [crest18_end h]
  exact le_max_right _ _

theorem crest18_right_neg (hd : 0 < d) (hu : d < u) (hv : u < crest18U d) :
    crest18I d u < 0 := by
  rcases le_total d (floor18Z/2) with h|h
  · exact (crest18_root ⟨hd.le,h⟩).before hu hv
  rw [crest18_end h,lt_max_iff] at hv
  rcases hv with hx|hx <;> linarith only [hx,h,hu,hd]

theorem crest18_right_pos (hd : 0 < d) (hu : d < u) (hv : crest18U d < u) :
    0 < crest18I d u := by
  rcases le_total d (floor18Z/2) with h|h
  · exact (crest18_root ⟨hd.le,h⟩).after hv
  exact crest18_above h hu

theorem crest18_fall (hd : 0 < d) : StrictAntiOn (crest18H d) (Icc d (crest18U d)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ h => (crest18_d hd.le (hd.trans_le h.1)).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Icc] at ht
  have hx := hd.trans ht.1
  have ha := floor18_a_pos (add_pos hd hx)
  rw [(crest18_d hd.le hx).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (crest18_right_neg hd ht.1 ht.2) (exp_pos _)) (by positivity)

theorem crest18_rise (hd : 0 < d) :
    StrictMonoOn (crest18H d) (Ici (max d (crest18U d))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ h => (crest18_d hd.le (hd.trans_le ((le_max_left _ _).trans h))).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ici,mem_Ioi,max_lt_iff] at ht
  have hx := hd.trans ht.1
  have ha := floor18_a_pos (add_pos hd hx)
  rw [(crest18_d hd.le hx).deriv]
  exact div_pos (mul_pos (crest18_right_pos hd ht.1 ht.2) (exp_pos _)) (by positivity)

end Selection
