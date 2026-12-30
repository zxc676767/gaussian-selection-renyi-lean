import ZoneSchedule
import ZoneMarks
import ZoneValue

/-! One node/weight rule on [-1,1], the fixed partition, and the same
interpolation parameters for the complete collection of 32 tests. -/
noncomputable section
open Real
namespace Selection

def zoneTable (w x : Fin 64 → ℝ) (j : ZoneJob) :=
  zoneSamples (momentZoneG gridRate) (zoneSchedule w x) j

def ZoneArithmetic (w x : Fin 64 → ℝ) : Prop :=
  ∀ j ∈ zoneJobs, ZoneFinite (zoneTable w x j)

theorem zone_ready_fixed {w x : Fin 64 → ℝ} (h : ZoneQBase w x)
    {G : ℝ → ℝ} (hp : ZonePieces G) {j : ZoneJob} (hj : j ∈ zoneJobs)
    {k : ℕ} (hk : k < 384) :
    zoneReady G (zoneSchedule w x) (3*cos (zoneAngle 384 k)) j := by
  have hm := zone_marked_all j hj
  cases j with
  | tail b => exact zoneSchedule_accurate h hm hp hk
  | line a b =>
    rw [zoneMarked] at hm
    exact ⟨hm.1,zoneSchedule_accurate h hm.2.1 hp hk,zoneSchedule_accurate h hm.2.2 hp hk⟩

theorem zone_family {w x : Fin 64 → ℝ}
    (h : ZoneQBase w x) (hp : ZonePieces (momentZoneG gridRate))
    (ha : ∀ j ∈ zoneJobs, ZoneRing (zoneTruth (momentZoneG gridRate) j))
    (hd : ZoneArithmetic w x) : zoneCert32 := by
  apply zoneJobs_verified
  intro j hj
  exact zone_job_verified gridRate_valid (ha j hj)
    (fun _ hk => zone_ready_fixed h hp hj hk) (hd j hj)

end Selection
