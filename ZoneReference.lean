import ZoneQGauss
import ZoneInputs

/-! Canonical weights leave only a finite algebraic condition on the nodes. -/
noncomputable section
open Set
namespace Selection

def ZoneRule (x : Fin 64 → ℝ) :=
  ZoneQOrthogonal (-1) 1 (Lagrange.nodal Finset.univ x)

theorem zone_reference {x : Fin 64 → ℝ}
    (ho : ZoneRule x) (hp : ZonePieces (momentZoneG gridRate))
    (hm : ∀ j ∈ zoneJobs, ZoneOuter (momentZoneG gridRate) j)
    (hc : ZoneArithmetic (zoneQWeight (-1) 1 x) x) :
    zoneCert32 :=
  zone_family (zoneQ_gauss ho) hp (fun j hj =>
    zone_outer_ring (momentZoneG_kernel gridRate_valid) (hm j hj)) hc

end Selection
