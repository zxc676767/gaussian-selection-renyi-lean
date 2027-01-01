import Run18CrestSlope

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_left_drop (hd : 0 < d) (hu : 0 ≤ u) (h : u < v) (hv : v ≤ d)
    (ht : v ≤ crest18U d) : race18G d v < race18G d u := by
  have hp := hu.trans_lt h
  have hz : d+v ≤ floor18Z := by
    rcases le_total d (floor18Z/2) with hh|hh
    · linarith only [hh,hv]
    rw [crest18_end hh,le_max_iff] at ht
    linarith only [ht.resolve_right hp.not_le]
  rw [crest18_f hp.le hv,crest18_f hu (h.le.trans hv)]
  exact mul_lt_mul_of_pos_left (floor18_f_left
    ⟨add_pos_of_pos_of_nonneg hd hu,(show d+u ≤ d+v by linarith only [h]).trans hz⟩
    ⟨add_pos hd hp,hz⟩ (by linarith only [h])) (by positivity)

theorem crest18_left_rise (hd : 0 < d) (hu : crest18U d ≤ u) (h : u < v) (hv : v ≤ d) :
    race18G d u < race18G d v := by
  have hp := (crest18_nonneg hd.le).trans hu
  have hz : floor18Z ≤ d+u := by
    rcases le_total d (floor18Z/2) with hh|hh
    · linarith only [hh,hu,h,hv,(crest18_root ⟨hd.le,hh⟩).bounds.1]
    rw [crest18_end hh,max_le_iff] at hu
    linarith only [hu.1]
  have he : d+u < d+v := by linarith only [h]
  rw [crest18_f hp (h.le.trans hv),crest18_f (hp.trans h.le) hv]
  exact mul_lt_mul_of_pos_left (floor18_f_right hz (hz.trans he.le) he) (by positivity)

theorem crest18_drop (hd : 0 < d) : StrictAntiOn (race18G d) (Icc 0 (crest18U d)) := by
  intro u hu v hv h
  rcases le_total v d with h₁|h₁
  · exact crest18_left_drop hd hu.1 h h₁ hv.2
  have hr := crest18_fall hd
  rcases le_total d u with h₂|h₂
  · rw [crest18_h h₁,crest18_h h₂]
    exact hr ⟨h₂,hu.2⟩ ⟨h₁,hv.2⟩ h
  have hl : race18G d v ≤ race18G d d := by
    rw [crest18_h h₁,crest18_h le_rfl]
    exact hr.antitoneOn ⟨le_rfl,h₁.trans hv.2⟩ ⟨h₁,hv.2⟩ h₁
  rcases h₂.eq_or_lt with he|he
  · rw [he,crest18_h h₁,crest18_h le_rfl]
    exact hr ⟨le_rfl,h₁.trans hv.2⟩ ⟨h₁,hv.2⟩ (he ▸ h)
  exact hl.trans_lt (crest18_left_drop hd hu.1 he le_rfl (h₁.trans hv.2))

end Selection
