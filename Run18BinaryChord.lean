import Run18BinaryGap

/-! The binary chord in Lemma 211, parametrized first by the
Gaussian threshold and then by the probability itself. -/
noncomputable section
open Real Set ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem bin18_strict {x : ℝ} (hx : x ≠ 0) : bin18Gap x < 0 := by
  have hp := (BinaryTest.shape_mono bin18_slope
    (continuous_iff_continuousAt.mpr (fun y => (bin18_gap_d y).continuousAt))
    bin18_gap_zero bin18_gap_lim bin18_sign).1
  rcases lt_or_gt_of_ne hx with h|h
  · have he : bin18Gap (-x) = bin18Gap x := by
      rw [bin18Gap,bin18Gap,triad_pdf_even,neg_neg]
      ring
    exact he.symm.trans_lt (hp _ (neg_pos.mpr h))
  exact hp _ h

theorem bin18_pdf (x : ℝ) :
    bin18C * gaussianPDFReal 0 1 x ≤ bin18H (gaussianPhi x) ∧
    (bin18C * gaussianPDFReal 0 1 x = bin18H (gaussianPhi x) ↔ x = 0) := by
  have he : bin18Gap x = bin18C * gaussianPDFReal 0 1 x - bin18H (gaussianPhi x) := by
    rw [bin18Gap,bin18H,show 1-gaussianPhi x = gaussianPhi (-x) by
      linarith only [triad_phi_add_neg x]]
    ring
  by_cases h : x = 0
  · rw [h,bin18_gap_zero] at he
    have hh := sub_eq_zero.mp he.symm
    exact ⟨by rw [h,hh],fun _ => h,fun _ => by rw [h,hh]⟩
  have hh := sub_neg.mp (he.symm.trans_lt (bin18_strict h))
  exact ⟨hh.le,fun heq => (hh.ne heq).elim,fun h' => (h h').elim⟩

theorem bin18_inverse {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : ∃ x, gaussianPhi x = p := by
  obtain ⟨l,hl⟩ := (triad_Phi_bot.eventually (Iio_mem_nhds hp.1)).exists
  obtain ⟨r,hr⟩ := (triad_Phi_top.eventually (Ioi_mem_nhds hp.2)).exists
  have hc : Continuous gaussianPhi :=
    continuous_iff_continuousAt.mpr fun x => (gaussianPhi_deriv x).continuousAt
  exact intermediate_value_univ l r hc ⟨le_of_lt hl,le_of_lt hr⟩

def bin18G (p : ℝ) : ℝ :=
  if h : p ∈ Ioo (0:ℝ) 1 then gaussianPDFReal 0 1 (bin18_inverse h).choose else 0

theorem bin18_profile (x : ℝ) : bin18G (gaussianPhi x) = gaussianPDFReal 0 1 x := by
  have h : gaussianPhi x ∈ Ioo (0:ℝ) 1 := ⟨gaussianPhi_pos x,gaussianPhi_lt_one x⟩
  rw [bin18G,dif_pos h,gaussianPhi_strict.injective (bin18_inverse h).choose_spec]

end Selection
