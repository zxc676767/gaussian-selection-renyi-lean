import Run18RegimeScale

/-! Dominate the two terms of the Gaussian loss by a common
dimension-dependent error coefficient. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {K E k u a h x : ℝ}

theorem regime18_loss (hn : 3 ≤ n) (hK : 10 ≤ K) (hk : K ≤ k) :
    lowband18Loss (↑(n-1 : ℕ):ℝ) k ≤ regime18E n K*k := by
  have hp : 0 < K := by linarith only [hK]
  have hq := hp.trans_le hk
  have hr : 0 < (↑(n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : 1 ≤ k/K := (one_le_div hp).mpr hk
  have hl := one_le_mul_of_one_le_of_one_le hi (regime18_base hK)
  have ht := mul_le_mul_of_nonneg_left hl hr.le
  have h1 := log_le_sub_one_of_pos hr
  rw [lowband18Loss,mul_assoc,log_mul hr.ne' (by positivity)]
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h1 ht ⊢
  have he : regime18E n K*k = (n:ℝ)*(k/K*log (regime18J K)) := by
    unfold regime18E
    ring
  rw [he]
  linarith only [ht,h1,regime18_scale hK hk]

theorem regime18_ratio (hm : 0 < m) (hl : l ≤ n) (hl' : 0 < l)
    (hK : 10 ≤ K) (hk : K ≤ k) : log ((l:ℝ)/m) ≤ regime18E n K*k := by
  have hu : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (l:ℝ)/m := div_pos (Nat.cast_pos.mpr hl') (Nat.cast_pos.mpr hm)
  have ht : (l:ℝ)/m ≤ n := (div_le_self (Nat.cast_nonneg l) hu).trans (by exact_mod_cast hl)
  exact (log_le_sub_one_of_pos hp).trans ((sub_le_self _ zero_le_one).trans
    (ht.trans (regime18_level hK hk n)))

end Selection
