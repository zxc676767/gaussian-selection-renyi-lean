import ZoneFull
import Cert8Line

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset
theorem slide11_accurate {c y : ℝ} (hc : ZoneMark c) (hy : |y| ≤ 3) :
    (zoneSchedule zoneW zoneX c).Accurate (momentZoneG gridRate) c y := by
  refine ⟨zoneSchedule_valid zone_fixed_rule hc,?_⟩
  intro i hi f hf
  change i < 55-zoneIndex c at hi
  have hlt : zoneIndex c + i < 55 := by omega
  have hr : PanelRange (zoneZ (zoneIndex c+i)) (zoneZ (zoneIndex c+i+1)) :=
    fun _ hz => grid_panel_rect hlt hz
  have hg : LocalWeight (momentZoneG gridRate) (zoneZ (zoneIndex c+i)) (zoneZ (zoneIndex c+i+1)) :=
    grid_panel_hol stripPhi stripPhi_diff stripPhi_nonzero stripPhi_bound stripPhi_real hlt
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl
  · exact (strip_f_factor.panel hg hr hy).panel (zone_segment hlt).1
  · exact (strip_m_factor.panel hg hr hy).panel (zone_segment hlt).1
  exact (strip_q_factor.panel hg hr hy).panel (zone_segment hlt).1

theorem slide11_error {y : ℝ} {a : Option ℕ} (ha : a.getD 0 ≤ 55) (hy : |y| ≤ 3) :
    let c := (a.map zoneZ).getD (-10)
    let u := zoneCutU (a.map zoneZ) y
    let G := momentZoneG gridRate
    |gridFixedF c y - zoneQF G u y| ≤ 1/10^50 ∧
    |gridFixedM c y - zoneQM G u y| ≤ 1/10^50 ∧
    |gridFixedQ c y - zoneQQ G u y| ≤ 1/10^50 := by
  have hc : ZoneMark ((a.map zoneZ).getD (-10)) := by
    rw [cert8_cut_tick]
    refine ⟨?_, a.getD 0,ha,rfl⟩
    rw [← zoneZ_first]
    exact grid_panel_mono (Nat.zero_le _) ha
  have h := ZonePlan.Accurate.cut gridRate_valid hy (a := a.map zoneZ) (slide11_accurate hc hy)
  simp only [grid_fixed_F hc,grid_fixed_M hc,grid_fixed_Q hc] at h
  exact h

end Selection
