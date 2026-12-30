import ZoneExtract
import RingCos

/-! The arithmetic target consists of the coefficients of a fully
specified polynomial. No Bernstein representation is assumed. -/
noncomputable section
open Polynomial Real
namespace Selection

def ZoneFinite (v : ℕ → ℝ) : Prop :=
  ∀ j ≤ 8192, ((8192:ℕ).choose j : ℝ) * (1/10^18) ≤
    (zoneLift 8192 384 (zoneCoeff 384 v)).coeff j

theorem zone_lower_norm {P : ℝ[X]} {j M : ℕ} (hj : j ≤ M)
    (h : (M.choose j : ℝ) * (1/10^18) ≤ P.coeff j) :
    (1:ℝ)/10^18 ≤ zoneD M P j := by
  have hp : (0:ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [zoneD,le_div_iff₀ hp,mul_comm]
  exact h

theorem zone_cert_of_finite {B : ℝ → ℝ} {v : ℕ → ℝ} (h : ZoneRing B)
    (hn : ∀ j < 384, |v j-B (3*cos (zoneAngle 384 j))| ≤ 1/10^27) (hc : ZoneFinite v) :
    ZoneCertificate B := by
  obtain ⟨a,ha⟩ := h.fit
  exact ⟨a,v,zoneD 8192 (zoneLift 8192 384 (zoneCoeff 384 v)),ha,hn,
    zone_bern_repr (by decide : 384 ≤ 8192+1) _,
    fun j hj => zone_lower_norm hj (hc j hj)⟩

end Selection
