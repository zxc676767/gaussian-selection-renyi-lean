import Run18LawUniform

/-! Description without the auxiliary root predicate. Uniqueness holds
on the whole open ray above the depth, even at depth zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem law18_equation {d : ℝ} (hd : d ∈ Ico (0:ℝ) (floor18Z/2)) :
    d < crest18U d ∧ ∀ u : ℝ, d < u →
      (exp ((d+u)/2) = 1+u+√(d*u) ↔ u = crest18U d) := by
  have hr := crest18_root (Ico_subset_Icc_self hd)
  refine ⟨hd.2.trans_le hr.bounds.1,?_⟩
  intro u hu
  rw [sqrt_mul hd.1,←sub_eq_zero]
  change crest18I d u = 0 ↔ u = crest18U d
  refine ⟨fun he => ?_,fun he => he.symm ▸ hr.zero⟩
  rcases lt_trichotomy u (crest18U d) with h|h|h
  · exact False.elim ((hr.before hu h).ne he)
  · exact h
  exact False.elim ((hr.after h).ne' he)

theorem law18_shape :
    crest18U 0 = floor18Z ∧ crest18U rare18D = dagger18Z ∧
    StrictMonoOn crest18U (Icc 0 rare18D) ∧
    StrictAntiOn crest18U (Icc rare18D floor18Z) ∧
    (∀ d ∈ Icc (floor18Z/2) floor18Z, crest18U d = floor18Z-d) ∧
    (∀ d ∈ Ici floor18Z, crest18U d = 0) := by
  refine ⟨crest18_zero,crest18_peak.2,crest18_up,crest18_down,?_,?_⟩
  · intro d hd
    exact (crest18_end hd.1).trans (max_eq_left (sub_nonneg.mpr hd.2))
  intro d hd
  exact (crest18_end ((half_le_self floor18_z_pos.le).trans hd)).trans
    (max_eq_right (sub_nonpos.mpr hd))

end Selection
