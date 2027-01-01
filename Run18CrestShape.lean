import Run18CrestConcave

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_strict_peak (hd : d ∈ Icc (0:ℝ) (floor18Z/2)) (hne : d ≠ rare18D) :
    crest18U d < dagger18Z := by
  have h := crest18_root hd
  apply lt_of_le_of_ne h.bounds.2
  intro he
  have hz := h.zero
  rw [he] at hz
  have hf : √d-rare18A ≠ 0 := by
    intro hx
    apply hne
    rw [←sq_sqrt hd.1,sub_eq_zero.mp hx]
    rfl
  have ht := crest18_cap hd.1
  exact (div_pos (mul_pos (sq_pos_of_ne_zero hf) (exp_pos _)) (by norm_num : (0:ℝ)<2)).not_le
    (ht.trans_eq hz)

theorem crest18_up : StrictMonoOn crest18U (Icc 0 rare18D) := by
  intro d hd e he h
  have hp := crest18_peak.1
  have hs : d ∈ Icc (0:ℝ) (floor18Z/2) := ⟨hd.1,hd.2.trans hp.2.le⟩
  rcases he.2.eq_or_lt with he'|he'
  · rw [he',crest18_peak.2]
    exact crest18_strict_peak hs (h.trans_eq he').ne
  have ht := crest18_chord hs (Ioo_subset_Icc_self hp) h he'
  rw [crest18_peak.2,min_eq_left (crest18_root hs).bounds.2] at ht
  exact ht

theorem crest18_down_left : StrictAntiOn crest18U (Icc rare18D (floor18Z/2)) := by
  intro d hd e he h
  have hp := crest18_peak.1
  have hs : e ∈ Icc (0:ℝ) (floor18Z/2) := ⟨hp.1.le.trans he.1,he.2⟩
  rcases hd.1.eq_or_lt with hd'|hd'
  · rw [←hd',crest18_peak.2]
    exact crest18_strict_peak hs (hd'.trans_lt h).ne'
  have ht := crest18_chord (Ioo_subset_Icc_self hp) hs hd' h
  rw [crest18_peak.2,min_eq_right (crest18_root hs).bounds.2] at ht
  exact ht

theorem crest18_down : StrictAntiOn crest18U (Icc rare18D floor18Z) := by
  intro d hd e he h
  rcases le_total e (floor18Z/2) with he'|he'
  · exact crest18_down_left ⟨hd.1,h.le.trans he'⟩ ⟨he.1,he'⟩ h
  rw [crest18_end he',max_eq_left (sub_nonneg.mpr he.2)]
  rcases le_total (floor18Z/2) d with hd'|hd'
  · rw [crest18_end hd',max_eq_left (sub_nonneg.mpr hd.2)]
    linarith only [h]
  rcases hd'.eq_or_lt with hx|hx
  · rw [hx,crest18_mid]
    linarith only [hx,h]
  have hh := crest18_down_left ⟨hd.1,hd'⟩ (right_mem_Icc.mpr crest18_peak.1.2.le) hx
  rw [crest18_mid] at hh
  linarith only [hh,he']

end Selection
