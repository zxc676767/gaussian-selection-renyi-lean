import MillsConvex

/-! Convexity of the shifted reverse-hazard ratio in the ℓ-coordinate.
A tangent remainder of q replaces a three-column determinant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def shiftedHazard (d x : ℝ) := gaussianOmega (x-d) / gaussianOmega x
def shiftedSlope (d x : ℝ) :=
  shiftedHazard d x * (millsL x - millsL (x-d)) / millsV x

theorem shiftedHazard_deriv (d x : ℝ) :
    HasDerivAt (shiftedHazard d) (shiftedHazard d x * (millsL x - millsL (x-d))) x := by
  have hd := (gaussianOmega_deriv (x-d)).comp x ((hasDerivAt_id' x).sub_const d)
  convert hd.div (gaussianOmega_deriv x) (gaussianOmega_pos x).ne' using 1
  simp only [Function.comp_def,shiftedHazard,millsL]
  field_simp [(gaussianOmega_pos x).ne']
  ring

theorem shiftedSlope_deriv (d x : ℝ) :
    HasDerivAt (shiftedSlope d)
      (shiftedHazard d x * (millsQ (x-d) - millsQ x -
        millsSlope x * (millsL (x-d)-millsL x)) / millsV x) x := by
  have hd := (millsL_deriv (x-d)).comp x ((hasDerivAt_id' x).sub_const d)
  convert ((shiftedHazard_deriv d x).mul ((millsL_deriv x).sub hd)).div
    (millsV_deriv x) (millsV_pos x).ne' using 1
  simp only [Function.comp_def,millsSlope,millsQ]
  field_simp [(millsV_pos x).ne']
  ring

theorem shiftedSlope_strict {d : ℝ} (hd : 0 < d) : StrictMono (shiftedSlope d) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(shiftedSlope_deriv d x).deriv]
  exact div_pos (mul_pos (div_pos (gaussianOmega_pos _) (gaussianOmega_pos _))
    (sub_pos.mpr (millsQ_tangent (sub_lt_self x hd)))) (millsV_pos _)

def millsW (d u : ℝ) := shiftedHazard d (millsX u)

theorem millsW_deriv (d : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (millsW d) (shiftedSlope d (millsX u)) u := by
  have h := (shiftedHazard_deriv d (millsX u)).comp u (millsX_deriv hu)
  rw [shiftedSlope, div_eq_mul_inv]
  exact h

theorem millsW_convex {d : ℝ} (hd : 0 < d) :
    StrictConvexOn ℝ (Ioi 0) (millsW d) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
    (fun _ hu => (millsW_deriv d hu).continuousAt.continuousWithinAt)
  intro u hu
  have hp : 0 < u := interior_subset hu
  have h := (shiftedSlope_deriv d (millsX u)).comp u (millsX_deriv hp)
  have he : deriv (millsW d) =ᶠ[𝓝 u] shiftedSlope d ∘ millsX := by
    filter_upwards [lt_mem_nhds hp] with z hz
    exact (millsW_deriv d hz).deriv
  change 0 < deriv (deriv (millsW d)) u
  rw [(h.congr_of_eventuallyEq he).deriv]
  exact mul_pos (div_pos (mul_pos (div_pos (gaussianOmega_pos _) (gaussianOmega_pos _))
    (sub_pos.mpr (millsQ_tangent (sub_lt_self _ hd)))) (millsV_pos _))
      (inv_pos.mpr (millsV_pos _))

end Selection
