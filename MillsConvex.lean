import MillsVariable
import MillsTangent

/-! The first assertion of Lemma 215, in the stated independent
variable u = ℓ(x), on its entire domain. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace Selection

def millsCoordinateQ (u : ℝ) := millsQ (millsX u)

theorem millsCoordinateQ_eq (x : ℝ) : millsCoordinateQ (millsL x) =
    deriv (deriv gaussianOmega) x / gaussianOmega x := by
  rw [millsCoordinateQ,millsX_l,(gaussianOmega_second x).deriv,mul_div_cancel_left₀ _
    (gaussianOmega_pos x).ne']

theorem millsCoordinateQ_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt millsCoordinateQ (millsSlope (millsX u)) u := by
  have hd := (millsQ_deriv (millsX u)).comp u (millsX_deriv hu)
  rw [mul_assoc, mul_inv_cancel₀ (millsV_pos _).ne', mul_one] at hd
  exact hd

theorem millsCoordinateQ_second {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv millsCoordinateQ) (millsB (millsX u)/(millsV (millsX u))^3) u := by
  have hd := (millsSlope_deriv (millsX u)).comp u (millsX_deriv hu)
  rw [show millsB (millsX u) / millsV (millsX u) ^ 2 * (millsV (millsX u))⁻¹ =
    millsB (millsX u) / (millsV (millsX u))^3 by simp only [div_eq_mul_inv,← inv_pow]; ring] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with z hz
  exact (millsCoordinateQ_deriv hz).deriv

theorem lemma215_first {u : ℝ} (hu : 0 < u) :
    0 < deriv (deriv millsCoordinateQ) u := by
  rw [(millsCoordinateQ_second hu).deriv]
  exact div_pos (millsB_pos _) (pow_pos (millsV_pos _) _)

theorem millsCoordinateQ_convex : StrictConvexOn ℝ (Ioi 0) millsCoordinateQ := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
    (fun _ hu => (millsCoordinateQ_deriv hu).continuousAt.continuousWithinAt)
  exact fun _ hu => lemma215_first (interior_subset hu)

end Selection
