import GridPanel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.UniformSpace.HeineCantor

/-! On a fixed compact subset of the strip, the quotient of two
sufficiently close values lies in the open unit disc about one. This
gives a single finite subdivision for all radial paths. -/
noncomputable section
open Set Complex Metric
namespace Selection

def gridPanelDisk : Set ℂ := closedBall 0 30 ∩ {z : ℂ | |z.im| ≤ 1.21}

theorem grid_panel_compact : IsCompact gridPanelDisk :=
  (isCompact_closedBall (0:ℂ) 30).inter_right
    (isClosed_le Complex.continuous_im.abs continuous_const)

theorem grid_panel_mem {z : ℂ} :
    z ∈ gridPanelDisk ↔ ‖z‖ ≤ 30 ∧ |z.im| ≤ 1.21 := by
  simp only [gridPanelDisk,mem_inter_iff,mem_closedBall,dist_zero_right,mem_setOf_eq]

theorem grid_panel_scale {z : ℂ} (hz : z ∈ gridPanelDisk)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : (a:ℂ)*z ∈ gridPanelDisk := by
  obtain ⟨hn,hi⟩ := grid_panel_mem.mp hz
  rw [grid_panel_mem,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.mul_im,
    ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,_root_.abs_of_nonneg ha]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg z) ha').trans hn,
    (mul_le_of_le_one_left (_root_.abs_nonneg z.im) ha').trans hi⟩

theorem grid_panel_ratio (Φ : ℂ → ℂ) (hd : Continuous Φ)
    (hn : ∀ z : ℂ, |z.im| ≤ 1.21 → Φ z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ gridPanelDisk, ∀ w ∈ gridPanelDisk,
      dist z w < δ → Φ z / Φ w ∈ slitPlane := by
  have hne : gridPanelDisk.Nonempty := ⟨0,grid_panel_mem.mpr (by norm_num)⟩
  obtain ⟨z₀,hz₀,hmin⟩ := grid_panel_compact.exists_isMinOn hne hd.norm.continuousOn
  have h0 : 0 < ‖Φ z₀‖ := norm_pos_iff.mpr (hn z₀ hz₀.2)
  obtain ⟨δ,hδ,hsmall⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (grid_panel_compact.uniformContinuousOn_of_continuous hd.continuousOn) _ h0
  refine ⟨δ,hδ,?_⟩
  intro z hz w hw hdist
  have hw' := hn w hw.2
  have hgap : dist (Φ z) (Φ w) < ‖Φ w‖ :=
    (hsmall z hz w hw hdist).trans_le (hmin hw)
  rw [dist_eq_norm] at hgap
  have he : ‖(Φ z - Φ w) / Φ w‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hw')]
    exact hgap
  have h := Complex.mem_slitPlane_of_norm_lt_one he
  rw [sub_div,div_self hw',show 1+(Φ z / Φ w-1) = Φ z / Φ w by ring] at h
  exact h

theorem grid_panel_subdivide (Φ : ℂ → ℂ) (hd : Continuous Φ)
    (hn : ∀ z : ℂ, |z.im| ≤ 1.21 → Φ z ≠ 0) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ ∀ z ∈ gridPanelDisk, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ 1 → b-a = 1/(n:ℝ) → Φ ((b:ℂ)*z) / Φ ((a:ℂ)*z) ∈ slitPlane := by
  obtain ⟨δ,hδ,hsmall⟩ := grid_panel_ratio Φ hd hn
  obtain ⟨n,hn⟩ := exists_nat_gt (30/δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨n,hn',?_⟩
  intro z hz a b ha hab hb hba
  apply hsmall _ (grid_panel_scale hz (ha.trans hab) hb) _
    (grid_panel_scale hz ha (hab.trans hb))
  rw [dist_eq_norm,← sub_mul,← ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg (sub_nonneg.mpr hab),hba,one_div,inv_mul_eq_div]
  rw [div_lt_iff₀ hn',mul_comm]
  exact (grid_panel_mem.mp hz).1.trans_lt ((div_lt_iff₀ hδ).mp hn)

end Selection
