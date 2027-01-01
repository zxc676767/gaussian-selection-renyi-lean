import TwoLevelLaw

/-! Tail mass at any order above one. The exponential correction is
kept explicit, even at dimensions close to the bottom of the range. -/
noncomputable section
open Real Set
namespace Selection

variable {m : ℕ} {a b h x : ℝ}

theorem barrier18_power (a : ℝ) (hx : 0 < x) :
    x ^ a = x * x ^ (a-1) := by
  calc
    _ = x ^ ((1:ℝ) + (a-1)) := by rw [show 1+(a-1) = a by ring]
    _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]

theorem barrier18_moment (hm : 0 < m) (ha : 1 < a) (hb : b ∈ Ioo (0:ℝ) 1) :
    twoPower 1 m a b ≤ b + (1-b)*exp (-((a-1)*log m)) := by
  have hx := Nat.cast_pos (α := ℝ) |>.mpr hm
  have ht := sub_pos.mpr hb.2
  have hx' := div_pos ht hx
  have hs : b^(a-1) ≤ 1 := Real.rpow_le_one hb.1.le hb.2.le (sub_nonneg.mpr ha.le)
  have he : exp (-((a-1)*log m)) = (1/(m:ℝ)) ^ (a-1) := by
    rw [Real.rpow_def_of_pos (one_div_pos.mpr hx),one_div,log_inv,neg_mul,mul_comm]
  rw [twoPower,Nat.cast_one,div_one,one_mul,barrier18_power a hb.1,barrier18_power a hx',
    ←mul_assoc (m:ℝ),mul_div_cancel₀ _ hx.ne',he]
  exact add_le_add (mul_le_of_le_one_right hb.1.le hs)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx'.le
      (div_le_div_of_nonneg_right (sub_le_self _ hb.1.le) hx.le) (sub_nonneg.mpr ha.le)) ht.le)

theorem barrier18_mass (hm : 0 < m) (ha : 1 < a) (hr : TwoRoot 1 m a h b) :
    (1-b)*(1-exp (-((a-1)*log m))) ≤ 1-exp (-((a-1)*h)) ∧
      1-exp (-((a-1)*h)) ≤ (a-1)*h := by
  have hb : 0 < b := lt_trans (by positivity) hr.1.1
  have he := hr.2
  rw [show (1-a)*h = -((a-1)*h) by ring] at he
  constructor
  · linarith only [he,barrier18_moment hm ha (b := b) ⟨hb,hr.1.2⟩]
  linarith only [Real.add_one_le_exp (-((a-1)*h))]

end Selection
