import GridPanelHol
import StripCDF
import StripPanels
import StripMoments
import ZoneFixed

/-! Real integral tests and the actual finite expansion. No quadrature,
extension, tail, interpolation or error hypothesis occurs in the error theorem. -/
noncomputable section
open Set Real
namespace Selection

theorem zone_pieces_true : ZonePieces (momentZoneG gridRate) := by
  apply zone_pieces_of_weight
  · exact fun _ hi _ hz => grid_panel_rect hi hz
  exact fun _ hi => grid_panel_hol stripPhi stripPhi_diff stripPhi_nonzero
    stripPhi_bound stripPhi_real hi

def zoneB (j : ZoneJob) := zoneTruth (momentZoneG gridRate) j

theorem zone_node_true {j : ZoneJob} (hj : j ∈ zoneJobs) {k : ℕ} (hk : k < 384) :
    |zoneActual j k - zoneB j (3*cos (zoneAngle 384 k))| ≤ 1/10^27 :=
  zone_value_control gridRate_valid (zone_node_in k)
    (zone_ready_fixed zone_fixed_rule zone_pieces_true hj hk)

theorem zone_expansion_true {j : ZoneJob} (hj : j ∈ zoneJobs) (t : ℝ) :
    |zoneBern 8192 (zoneNormalized j) ((1+cos t)/2) - zoneB j (3*cos t)| < 1/10^22 := by
  obtain ⟨a,ha⟩ := zone_approximation_true gridRate_valid hj
  have hd (k : ℕ) (hk : k < 384) :
      |zoneActual j k - zoneCosFit 384 a (zoneAngle 384 k)| ≤ 1/10^27+zoneTol := by
    let Q := zoneB j (3*cos (zoneAngle 384 k))
    apply le_trans (abs_sub_le _ Q _)
    rw [abs_sub_comm Q]
    exact add_le_add (zone_node_true hj hk) (ha _)
  have hx := zone_fit_error t hd
  rw [show 2*↑(384:ℕ)=(768:ℝ) by norm_num,
    zone_bern_repr (by decide : 384 ≤ 8192+1)] at hx
  exact ((abs_sub_le _ _ _).trans (add_le_add hx (ha t))).trans_lt zone_interpolation_scale

theorem zone_accuracy {j : ZoneJob} (hj : j ∈ zoneJobs) {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) :
    |zoneBern 8192 (zoneNormalized j) ((1+y/3)/2) - zoneB j y| < 1/10^22 := by
  have ht := zone_expansion_true hj (arccos (y/3))
  rwa [cos_arccos (by linarith [hy.1]) (by linarith [hy.2]),show 3*(y/3)=y by ring] at ht

theorem zone_cert_of_coeff (hc : zoneCoeff32) : zoneCert32 :=
  zone_reference zoneX_rule zone_pieces_true
    (fun _ hj => zoneOuter_true gridRate_valid hj) (zone_table_iff.mp hc)

theorem PriceSolution.two_of_coeff {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hc : zoneCoeff32) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_cert32 ha hn (zone_cert_of_coeff hc)

end Selection
