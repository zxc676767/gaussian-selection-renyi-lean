import Run18CrestCompare

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_climb (hd : 0 < d) : StrictMonoOn (race18G d) (Ici (crest18U d)) := by
  intro u hu v hv h
  rcases le_total v d with h₁|h₁
  · exact crest18_left_rise hd hu h h₁
  have hr := crest18_rise hd
  have hv' : max d (crest18U d) ≤ v := max_le h₁ hv
  rcases le_total d u with h₂|h₂
  · rw [crest18_h h₂,crest18_h h₁]
    exact hr (max_le h₂ hu) hv' h
  have he : max d (crest18U d) ≤ d := max_le le_rfl (le_trans hu h₂)
  have hl : race18G d d ≤ race18G d v := by
    rw [crest18_h le_rfl,crest18_h h₁]
    exact hr.monotoneOn he hv' h₁
  rcases h₂.eq_or_lt with hh|hh
  · rw [hh,crest18_h le_rfl,crest18_h h₁]
    exact hr he hv' (hh ▸ h)
  exact (crest18_left_rise hd hu hh le_rfl).trans_le hl

theorem crest18_min (hd : 0 < d) (hv : 0 ≤ v) :
    0 ≤ min v (crest18U d) ∧ min v (crest18U d) ≤ v ∧
    ∀ u ∈ Icc (0:ℝ) v, u ≠ min v (crest18U d) →
      race18G d (min v (crest18U d)) < race18G d u := by
  have ht := le_min hv (crest18_nonneg hd.le)
  refine ⟨ht,min_le_left _ _,?_⟩
  intro u hu hn
  rcases hn.lt_or_lt with h|h
  · exact crest18_drop hd ⟨hu.1,h.le.trans (min_le_right _ _)⟩
      ⟨ht,min_le_right _ _⟩ h
  have he := (min_lt_iff.mp h).resolve_left (not_lt_of_ge hu.2)
  rw [min_eq_right (he.le.trans hu.2)]
  exact crest18_climb hd (mem_Ici.mpr (le_refl (crest18U d))) he.le he

theorem crest18_best (hd : 0 < d) (hu : 0 ≤ u) (hn : u ≠ crest18U d) :
    race18G d (crest18U d) < race18G d u := by
  rcases hn.lt_or_lt with h|h
  · exact crest18_drop hd ⟨hu,h.le⟩ ⟨crest18_nonneg hd.le,le_rfl⟩ h
  exact crest18_climb hd (mem_Ici.mpr (le_refl (crest18U d))) h.le h

end Selection
