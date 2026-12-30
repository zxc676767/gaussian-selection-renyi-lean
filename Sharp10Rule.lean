import Sharp9Center
import ZoneFixed
import GridLift
import GridPanel
import StripPanels
import StripCDF

/-! A single quadrature rule for every real shift of the equal-offset
three-label kernel. Only the panel weights and sample locations are
shared with the existing zone calculation. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10G3 (v : ℝ) := (gaussianPhi v)^3
def sharp10Rule := zoneSchedule zoneW zoneX (-10)
def sharp10Aq (y : ℝ) := sharp10Rule.value (zoneRawF sharp10G3 y)
def sharp10Bq (y : ℝ) := sharp10Rule.value (zoneRawM sharp10G3 y)
def sharp10Cq (y : ℝ) := sharp10Rule.value (zoneRawQ sharp10G3 y)

theorem sharp10G3_zone : momentZoneG (fun _ => 3) = sharp10G3 := by
  funext t
  have he : (∫ s in Ioi t, gaussianOmega s) = -log (gaussianPhi t) := by
    simpa only [sub_zero] using mills_tail_integral t 0
  unfold sharp10G3
  rw [momentZoneG,integral_mul_left,he,show -(3 * -log (gaussianPhi t)) =
    (↑(3:ℕ):ℝ) * log (gaussianPhi t) by push_cast; ring,
    exp_nat_mul,exp_log (gaussianPhi_pos _)]

theorem sharp10G3_prod : gaussianK (nearUniform 3) 0 = sharp10G3 := by
  funext t
  have hs : positiveSupport (nearUniform 3) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (nearUniform_pos (by decide) i))
  simp only [gaussianK,hs,Pi.zero_apply,sub_zero,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,sharp10G3]

theorem sharp10G3_panel {i : ℕ} (hi : i < 55) :
    LocalWeight sharp10G3 (zoneZ i) (zoneZ (i+1)) := by
  refine ⟨fun z => stripPhi z ^ 3,?_,?_⟩
  · intro z hz
    refine ⟨(stripPhi_diff z).pow 3,?_⟩
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _)
      (stripPhi_bound z (grid_panel_rect hi hz).1.le) 3).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [sq_nonneg z.im]
  intro t _
  simp only [sharp10G3,stripPhi_real,Complex.ofReal_pow]

theorem sharp10_accurate (hy : |y| ≤ 3) :
    sharp10Rule.Accurate sharp10G3 (-10) y := by
  refine ⟨zoneSchedule_valid zone_fixed_rule zone_first_mark,?_⟩
  intro i hi f hf
  change i < 55-zoneIndex (-10) at hi
  have hlt : zoneIndex (-10) + i < 55 := by omega
  have hr : PanelRange (zoneZ (zoneIndex (-10)+i)) (zoneZ (zoneIndex (-10)+i+1)) :=
    fun _ hz => grid_panel_rect hlt hz
  have hg := sharp10G3_panel hlt
  have he : RingExtension (zoneZ (zoneIndex (-10)+i)) (zoneZ (zoneIndex (-10)+i+1))
      (7/2) (10^6) f := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact strip_f_factor.panel hg hr hy
    · exact strip_m_factor.panel hg hr hy
    exact strip_q_factor.panel hg hr hy
  exact he.panel (zone_segment hlt).1

theorem sharp10_raw (hy : |y| ≤ 3) :
    |sharp10Aq y-(∫ t, zoneRawF sharp10G3 y t)| ≤ 1/10^50 ∧
    |sharp10Bq y-(∫ t, zoneRawM sharp10G3 y t)| ≤ 1/10^50 ∧
    |sharp10Cq y-(∫ t, zoneRawQ sharp10G3 y t)| ≤ 1/10^50 := by
  have ha := sharp10_accurate hy
  rw [← sharp10G3_zone] at ha
  have hs : MeasurableSet (Set.univ : Set ℝ) := MeasurableSet.univ
  have he : (Set.univ : Set ℝ) ∩ Ioc (-10) 20 = Ioc (-10) 20 := univ_inter _
  have h1 := ha.control gridRate_three hs he (f := zoneRawF (momentZoneG (fun _ => 3)) y) (by simp) (zoneQ_f_dom gridRate_three hy)
  have h2 := ha.control gridRate_three hs he (f := zoneRawM (momentZoneG (fun _ => 3)) y) (by simp) (zoneQ_m_dom gridRate_three hy)
  have h3 := ha.control gridRate_three hs he (f := zoneRawQ (momentZoneG (fun _ => 3)) y) (by simp) (zoneQ_q_dom gridRate_three hy)
  simp only [sharp10G3_zone,setIntegral_univ] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

end Selection
