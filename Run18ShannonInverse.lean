import Run18ShannonParam

/-! No derivative of the inverse entropy is required. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem shannon18_infinity : Tendsto shannon18X (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 (fun t => ?_)
  let r := max t 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu := shannon18_half r hr
  have hm := trace18_increasing trace18_shannon
  have hc := hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hu) hu.1
  rw [(trace18_boundary trace18_shannon).1] at hc
  filter_upwards [shannon18_small, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)]
    with h hh ht
  obtain ⟨hv,he⟩ := shannon18_parameter hh
  have hl : trace18B negMulLog (shannon18P (shannon18X h)) < trace18B negMulLog (shannon18P r) := by
    rw [trace18_B,he]
    exact ht
  apply le_trans (le_max_left t (1:ℝ))
  by_contra! hn
  exact (not_le.mpr hl) (hm.monotoneOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)
    (gaussianPhi_strict (neg_lt_neg hn)).le)

def shannon18V (D h : ℝ) := D*bin18G (shannon18P (shannon18X h))

theorem shannon18_best {n : ℕ} [NeZero n] {D h : ℝ}
    (hn : 1 < n) (hd : 0 < D) (hh : h ∈ Ioo 0 (log 2)) :
    IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p = h}) (shannon18V D h) ∧
    IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p ≤ h}) (shannon18V D h) := by
  obtain ⟨hu,he⟩ := shannon18_parameter hh
  have hp := trace18_pair hn hd trace18_shannon hu
  simpa only [trace18_H,trace18_B,he,shannon18V] using hp

end Selection
