import Run18AllInputs

/-! A common exceptional dimension for arbitrarily varying orders
bounded away from one. -/
noncomputable section
open Real Set
namespace Selection

def run18Limit (b : ℝ) : ℕ :=
  if 24/17 ≤ 1+b then 0 else
  if 1.23 ≤ 1+b then 3 else ⌊rankElementary (peak18Radius b)⌋₊

variable {a b c h : ℝ} {n : ℕ}

theorem run18_fall (hb : 0 < b) (h : b ≤ c) :
    peak18Radius c ≤ peak18Radius b := by
  have hp := peak18_floor_pos
  apply max_le_max
  · exact add_le_add le_rfl (one_div_le_one_div_of_le (mul_pos hb hp)
      (mul_le_mul_of_nonneg_right h hp.le))
  exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hb) (sqrt_le_sqrt h)

theorem run18_elementary (hb : 0 < b) (h : b ≤ c) :
    rankElementary (peak18Radius c) ≤ rankElementary (peak18Radius b) := by
  have hc := hb.trans_le h
  have hv := run18_fall hb h
  have hx : 0 ≤ peak18Radius c := le_max_of_le_right (by positivity)
  have hy := hx.trans hv
  unfold rankElementary
  apply mul_le_mul (mul_le_mul_of_nonneg_right hv (sqrt_nonneg _)) _ (exp_pos _).le (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hv 2) (by norm_num))

theorem run18_tail_test (hb : 0 < b) (ha : 1+b ≤ a) (hn : run18Limit b < n) :
    Run18Easy n a := by
  unfold run18Limit at hn
  split_ifs at hn with h1 h2
  · exact Or.inr (Or.inl (h1.trans ha))
  · exact Or.inl ⟨by omega,h2.trans ha⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  exact (run18_elementary hb (show b ≤ a-1 by linarith only [ha])).trans_lt
    (Nat.lt_of_floor_lt hn)

end Selection
