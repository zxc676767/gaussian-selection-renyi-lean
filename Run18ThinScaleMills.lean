import Run18StarPowerMills

/-! Cubing the simultaneous-exceedance bound recovers a fourth power of the one-dimensional tail. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k z : ℝ} {q : ℕ}

theorem thinscale18_cube (hz : 1 ≤ z) (he : gaussianPhi (-z) = x) :
    exp (-((√2*z)^2)/3)^3 ≤ (6*z*x)^4 := by
  have h := (star18_mills hz).2
  rw [he] at h
  have hv := pow_le_pow_left₀ (exp_pos _).le h 4
  apply le_trans _ hv
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply le_of_eq
  congr 1
  norm_num
  ring

theorem thinscale18_log (hk : 0 ≤ k) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (ha : a < 1/2) (hb : d ≤ exp (a*k)) :
    2 * (-log (2*s*exp (-k)/d)) ≤ 3*k := by
  have hd' := zero_lt_one.trans_le hd
  have hs' := zero_lt_one.trans_le hs
  have hl := log_le_log hd' hb
  rw [log_exp] at hl
  have hx := log_nonneg (show 1 ≤ 2*s by linarith)
  rw [log_div (by positivity) hd'.ne',log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith only [hl,hx,mul_le_mul_of_nonneg_right ha.le hk]

end Selection
