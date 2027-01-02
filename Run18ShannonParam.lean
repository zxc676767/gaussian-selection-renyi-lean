import Run18TraceSharp
import Run18ShannonEntropy

/-! Parameterizing the binary mass by a positive Gaussian threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem shannon18_spec (h : ℝ) :
    ∃ x, h ∈ Ioo 0 (log 2) →
      shannon18P x ∈ Ioo (0:ℝ) (1/2) ∧ bin18H (shannon18P x) = h := by
  by_cases hh : h ∈ Ioo 0 (log 2)
  · rw [← trace18_level] at hh
    obtain ⟨u,⟨hu,he⟩,_⟩ := trace18_unique trace18_shannon hh
    obtain ⟨x,hx⟩ := bin18_inverse (p := u) ⟨hu.1,by linarith only [hu.2]⟩
    rw [trace18_B] at he
    refine ⟨-x,fun _ => ?_⟩
    rw [shannon18P,neg_neg,hx]
    exact ⟨hu,he⟩
  exact ⟨0,fun t => False.elim (hh t)⟩

def shannon18X (h : ℝ) := (shannon18_spec h).choose

theorem shannon18_parameter {h : ℝ} (hh : h ∈ Ioo 0 (log 2)) :
    shannon18P (shannon18X h) ∈ Ioo (0:ℝ) (1/2) ∧
      bin18H (shannon18P (shannon18X h)) = h :=
  (shannon18_spec h).choose_spec hh

theorem shannon18_small : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (log 2) := by
  have hc : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)] with h hh ht
  exact ⟨hh,ht⟩

theorem shannon18_half (x : ℝ) (hx : 0 < x) :
    shannon18P x ∈ Ioo (0:ℝ) (1/2) := by
  have h := triad_phi_add_neg 0
  rw [neg_zero] at h
  have hl := gaussianPhi_strict (neg_lt_zero.mpr hx)
  exact ⟨shannon18_pos x,by unfold shannon18P; linarith only [hl,h]⟩

end Selection
