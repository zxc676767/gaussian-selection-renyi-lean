import MillsConvex
import LongRatio
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
open Set Real
namespace Selection

theorem osc9_normalized : StrictMono (fun x => millsQ x/(millsL x)^2) := by
  apply strictMono_of_deriv_pos
  intro x
  have hl := millsL_pos x
  have hv := millsV_pos x
  have hd := (millsQ_deriv x).div ((millsL_deriv x).pow 2) (pow_pos hl _).ne'
  rw [hd.deriv]
  suffices millsSlope x * millsV x * millsL x ^ 2 - millsQ x *
      (↑(2:ℕ) * millsL x ^ (2-1) * millsV x) = millsE x * millsL x by
    rw [this]
    exact div_pos (mul_pos (millsE_pos x) hl) (sq_pos_of_pos (sq_pos_of_pos hl))
  rw [millsSlope,sub_mul,div_mul_cancel₀ _ hv.ne']
  unfold millsE barrierE millsQ millsV
  ring

theorem osc9_at_zero :
    millsQ 0 / (millsL 0)^2 = 2 - π/2 := by
  have hp : 0 < 2*π := by positivity
  unfold millsQ millsV millsL
  rw [zero_add,long_omega_zero]
  rw [← sq,div_pow,sq_sqrt hp.le]
  have hπ := Real.pi_pos
  field_simp
  ring

theorem osc9_floor {x : ℝ} (hx : 0 ≤ x) : (2-π/2)*(millsL x)^2 ≤ millsQ x := by
  rw [← osc9_at_zero]
  exact (le_div_iff₀ (sq_pos_of_pos (millsL_pos x))).mp (osc9_normalized.monotone hx)

theorem osc9_tangent (x y : ℝ) :
    millsSlope x * (millsL y - millsL x) ≤ millsQ y - millsQ x := by
  rcases lt_trichotomy y x with h|h|h
  · exact (millsQ_tangent h).le
  · simp [h]
  have hinc : StrictMonoOn (fun t => millsQ t - millsSlope x * millsL t) (Ici x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro t _
      exact ((millsQ_deriv t).sub ((millsL_deriv t).const_mul (millsSlope x))).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [((millsQ_deriv t).sub ((millsL_deriv t).const_mul (millsSlope x))).deriv]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (millsSlope_strict ht) (millsV_pos t))
  have hh : millsQ x - millsSlope x * millsL x < millsQ y - millsSlope x * millsL y :=
    hinc (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  linarith

end Selection
