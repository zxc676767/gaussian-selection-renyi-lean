import ZoneOuter
import ZoneFamily
import ZoneQPower

/-! The complete reduction of the 32 tests to a reference rule,
analytic extension of the individual factors, and finite arithmetic. -/
noncomputable section
open Set
namespace Selection

structure ZoneInputs (w x : Fin 64 → ℝ) : Prop where
  nodes : ∀ j, x j ∈ Icc (-1:ℝ) 1
  powers : ZoneQPowers (-1) 1 w x 128
  panels : ZonePieces (momentZoneG gridRate)
  moments : ∀ j ∈ zoneJobs, ZoneOuter (momentZoneG gridRate) j
  coeffs : ZoneArithmetic w x

variable {w x : Fin 64 → ℝ}

theorem ZoneInputs.cert (h : ZoneInputs w x) : zoneCert32 :=
  zone_family (zoneQ_base_powers h.nodes h.powers) h.panels
    (fun j hj => zone_outer_ring (momentZoneG_kernel gridRate_valid) (h.moments j hj)) h.coeffs

theorem ZoneInputs.strict (h : ZoneInputs w x) : ∀ y ∈ Ioo (-3:ℝ) 3, gridTests y :=
  zone_cert_grid h.cert

theorem PriceSolution.two_of_zone_inputs {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hi : ZoneInputs w x) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_grid ha hn hi.strict

end Selection
