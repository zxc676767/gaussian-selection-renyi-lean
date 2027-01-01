import Run18CrownSpace
import Run18BarrierSpeed

/-! An envelope for the normalized tail at the test order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def crown18E (L δ k : ℝ) := exp (-(L/2)*k)/δ

variable {n : ℕ} {L δ k : ℝ}

theorem crown18_decay (hL : 0 < L) (δ : ℝ) :
    Tendsto (fun k : ℝ => crown18E L δ k * k) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (L/2)
    (by positivity)).div_const δ
  simp only [rpow_one,zero_div] at h
  exact h.congr (fun k => by dsimp only [crown18E];ring)

theorem crown18_tail (hL : 0 < L) (hd : 0 < δ) (hn : 2 < n) (hk : barrier18K (n-1) = k) :
    (1/(n:ℝ))^(crown18A L k-1)/δ ≤ crown18E L δ k := by
  have hp : 0 < k := (barrier18_K_pos (by omega : 1 < n-1)).trans_eq hk
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : k^2 ≤ 2*log n := by
    rw [← hk,← barrier18_K_sq (by omega : 0 < n)]
    exact pow_le_pow_left₀ (hp.le.trans_eq hk.symm) (crown18_mono hn) _
  unfold crown18E
  apply div_le_div_of_nonneg_right _ hd.le
  rw [rpow_def_of_pos (one_div_pos.mpr hv),log_div one_ne_zero hv.ne',
    log_one,zero_sub,crown18A,add_sub_cancel_left,exp_le_exp]
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hx hL.le]

end Selection
