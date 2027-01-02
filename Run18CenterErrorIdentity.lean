import Run18CenterLawScale

/-! Exact cancellation at the logarithmically corrected center.
Here u is the excess of the Renyi order over one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u : ℝ}

def centererr18A (u : ℝ) := exp (u*centerlaw18K u) - 1 -
  u*(2*centerlaw18K u - log (4*π*centerlaw18K u) + 1)

theorem centererr18_cancel (u : ℝ) :
    (2*horizon18Z-1)*centerlaw18Q u = u*(log (4*π*horizon18Z/u)-1) := by
  have hd : 0 < 2*horizon18Z-1 := by linarith only [horizon18_root.1]
  exact mul_div_cancel₀ _ hd.ne'

theorem centererr18_log_diff (hu : 0 < u) (hk : 0 < centerlaw18K u) :
    log (u*centerlaw18K u/horizon18Z) =
      log (4*π*centerlaw18K u) - log (4*π*horizon18Z/u) := by
  have hz := centerlaw18_z
  rw [←Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem centererr18_identity (hu : 0 < u) (hk : 0 < centerlaw18K u) :
    centererr18A u = exp horizon18Z * (exp (-centerlaw18Q u) - 1 - (-centerlaw18Q u)) +
      u * log (u*centerlaw18K u/horizon18Z) := by
  have hz : exp (u*centerlaw18K u) = exp horizon18Z * exp (-centerlaw18Q u) := by
    rw [centerlaw18_identity hu,sub_eq_add_neg,exp_add]
  rw [centererr18A,hz,centererr18_log_diff hu hk,horizon18_root.2.1]
  linarith only [centererr18_cancel u,centerlaw18_identity hu]

end Selection
