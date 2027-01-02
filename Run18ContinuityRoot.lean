import Run18ContinuityProfile

/-! Inversion at the right endpoint includes the uniform law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j : ℕ} {h : ℝ}

theorem continuity18_right (hj : 0 < j) :
    continuity18A j (continuity18R j) = continuity18R j := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold continuity18A continuity18R
  field_simp
  ring

theorem continuity18_edge (hj : 0 < j) :
    continuity18B j 0 = log j ∧ continuity18B j (continuity18R j) = log ((j:ℝ)+1) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hu := continuity18_right hj
  constructor
  · rw [continuity18B,negMulLog_zero,add_zero,continuity18A,sub_zero]
    simp only [negMulLog_eq_neg,one_div,log_inv,mul_neg,neg_neg,← mul_assoc,mul_inv_cancel₀ hj'.ne',one_mul]
  rw [continuity18B,hu,← add_one_mul,continuity18R]
  have h1 : 0 < (j:ℝ)+1 := by positivity
  simp only [negMulLog_eq_neg,one_div,log_inv,mul_neg,neg_neg,← mul_assoc,mul_inv_cancel₀ h1.ne',one_mul]

theorem continuity18_root (hj : 0 < j) (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1))) :
    ∃! u, u ∈ Ioc 0 (continuity18R j) ∧ continuity18B j u = h := by
  obtain ⟨h0,h1⟩ := continuity18_edge hj
  have hr : 0 ≤ continuity18R j := by unfold continuity18R; positivity
  have hh' : h ∈ Icc (continuity18B j 0) (continuity18B j (continuity18R j)) :=
    ⟨h0.trans_le hh.1.le,hh.2.trans_eq h1.symm⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hr (continuity18_cont j).continuousOn hh'
  refine ⟨u,⟨⟨hu.1.lt_of_ne ?_,hu.2⟩,he⟩,?_⟩
  · intro ez
    subst u
    exact hh.1.ne (h0.symm.trans he)
  rintro v ⟨hv,hv'⟩
  exact (continuity18_mono hj).injOn (Ioc_subset_Icc_self hv) hu (hv'.trans he.symm)

end Selection
