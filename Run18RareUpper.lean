import Run18RareTail
import Run18RareDual

/-! Upper bounds for any law, only its distinguished mass matters.
The first argument uses a different exponential parameter on each block. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n}

theorem rare18_upper (hp : Law p) (hn : 1 < n)
    (hd : 1-p i ∈ Ioo (0:ℝ) 1) (hl : rare18L (1-p i) ≤ barrier18K (n-1)) :
    gaussianWidth p ≤
      (1-p i)*(barrier18K (n-1)+rare18L (1-p i)+2/rare18L (1-p i)) := by
  have ht := (rare18_scale hd).1
  have hu := rare18_dual hp i zero_le_one ht (rare18_line ht hl)
  have hm : 0 < n-1 := by omega
  have h0 : 0 < (↑(n-1 : ℕ):ℝ) := Nat.cast_pos.mpr hm
  rw [(rare18_scale hd).2.2,barrier18_K_sq hm,
    show -(2*log (↑(n-1 : ℕ):ℝ))/2 = -log (↑(n-1 : ℕ):ℝ) by ring,
    exp_neg,exp_log h0,mul_inv_cancel₀ h0.ne'] at hu
  exact hu.trans_eq (by ring)

theorem rare18_pair_bound (hp : Law p) (hn : 1 < n)
    (hd : 1-p i ∈ Ioo (0:ℝ) 1) :
    let t := √(log (↑(n-1 : ℕ):ℝ)-log (1-p i))
    gaussianWidth p ≤ (1-p i)*(2*t+1/t) := by
  let m : ℝ := ↑(n-1 : ℕ)
  have hm : 1 ≤ m := by unfold m;exact_mod_cast (show 1 ≤ n-1 by omega)
  have hx := zero_lt_one.trans_le hm
  have hv := sub_pos.mpr ((log_neg hd.1 hd.2).trans_le (log_nonneg hm))
  let t := √(log m-log (1-p i))
  have ht : 0 < t := sqrt_pos.mpr hv
  have hh : ∀ y, exp (t*(y-t)) ≤ 0+rare18Tilt t y := by
    intro y
    rw [zero_add,rare18Tilt,mul_sub,←sq]
  have hu := rare18_dual hp i le_rfl ht hh
  have he : exp (-t^2/2)*(0+m*exp (-t^2/2)) = 1-p i := by
    rw [zero_add,mul_left_comm,←exp_add,show -t^2/2 + -t^2/2 = log (1-p i)-log m by
      unfold t;rw [sq_sqrt hv.le];ring,exp_sub,exp_log hd.1,exp_log hx,mul_div_cancel₀ _ hx.ne']
  rw [he] at hu
  exact hu.trans_eq (by change _ = (1-p i)*(2*t+1/t);ring)

end Selection
