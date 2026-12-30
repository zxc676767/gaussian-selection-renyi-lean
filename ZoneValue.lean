import ZoneLedger
import ZoneFinite

/-! Error propagation and coefficient extraction for the full list. -/
noncomputable section
open Real
namespace Selection

variable {r : ℝ → ℝ} {y : ℝ} {P : ℝ → ZonePlan} {j : ZoneJob}

theorem ZonePlan.Accurate.last (hr : MomentZoneRate r) (hy : |y| ≤ 3)
    {b : ℝ} {p : ZonePlan} (hp : p.Accurate (momentZoneG r) b y) :
    let G := momentZoneG r
    |p.value (zoneRawF G y)-momentZoneF G b y| ≤ 1/10^50 ∧
    |p.value (zoneRawM G y)-momentZoneM G b y| ≤ 1/10^50 := by
  have h := ZonePlan.Accurate.cut (a := some b) hr hy hp
  simp only [zoneCutU,zoneQF_mills,zoneQM_mills] at h
  exact ⟨h.1,h.2.1⟩

theorem zone_value_control (hr : MomentZoneRate r) (hy : |y| ≤ 3)
    (h : zoneReady (momentZoneG r) P y j) :
    |zoneApproxValue (momentZoneG r) P j y - zoneTruth (momentZoneG r) j y| ≤ 1/10^27 := by
  cases j with
  | tail b =>
    have he := ZonePlan.Accurate.last (p := P b) (b := b) hr hy h
    exact (zoneQ_exit hr hy he.1 he.2).le
  | line a b =>
    rw [zoneReady] at h
    have hu : 0 ≤ zoneCutU a y ∧ zoneCutU a y ≤ 8 := by
      cases a with
      | none => norm_num [zoneCutU]
      | some u => exact ⟨(millsL_pos _).le,zoneQ_u (h.1 u rfl) hy⟩
    have ht := ZonePlan.Accurate.cut (a := a) hr hy h.2.1
    have he := h.2.2.last hr hy
    exact (zoneQ_entry hr hy hu.1 hu.2 ht.1 ht.2.1 ht.2.2 he.1 he.2).le

theorem zone_node_in (k : ℕ) : |3*cos (zoneAngle 384 k)| ≤ 3 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)

theorem zone_job_verified (hr : MomentZoneRate r)
    (ha : ZoneRing (zoneTruth (momentZoneG r) j))
    (hn : ∀ k < 384, zoneReady (momentZoneG r) P (3*cos (zoneAngle 384 k)) j)
    (hd : ZoneFinite (zoneSamples (momentZoneG r) P j)) :
    ZoneCertificate (zoneTruth (momentZoneG r) j) :=
  zone_cert_of_finite ha (fun k hk => zone_value_control hr (zone_node_in k) (hn k hk)) hd

end Selection
