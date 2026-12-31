import Anchor11Entropy

/-! The opposite side of the binary anchor, by a uniform logarithmic tail estimate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c α β : ℝ}

theorem anchor11_exp189 : (189:ℝ) ≤ exp (21/4) := by
  rw [show (21:ℝ)/4=21/8+21/8 by ring,exp_add,←sq]
  exact (show (189:ℝ) ≤ 13.75^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) anchor11_exp21 2)

theorem anchor11_tail_log (hc : 0 < c) (hc' : c ≤ 1/378) :
    c*(1-log (2*c)) ≤ 0.0166 := by
  have h := add_one_le_exp (-(21/4)-log (2*c))
  rw [exp_sub,exp_log (by positivity),le_div_iff₀ (by positivity)] at h
  have hh : exp (-(21/4)) ≤ 1/189 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) anchor11_exp189
  linarith only [h,hc',hh]

theorem anchor11_tail_exp (hb : 0 < β) (hu : β ≤ 1/4) :
    exp (-(β*0.017)) < 1-0.0166*β := by
  apply lt_of_le_of_lt (anchor11_exp_neg (show 0 ≤ β*0.017 by positivity))
  linarith only [hb,mul_le_mul_of_nonneg_left hu hb.le]

theorem anchor11_tail_power (ha : 1 < α) (hu : α ≤ 1.25) (hc : 0 < c)
    (hc' : c ≤ 1/378) (hcb : c < b) (hba : b < a) (hs : a+b+c = 1) :
    exp ((1-α)*(log 2+0.017)) < a^α+b^α+c^α := by
  have hb := hc.trans hcb
  have hβ := sub_pos.mpr ha
  have hm := rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) (α-1)
  have h1 := orbit11_tangent ha (by norm_num : (0:ℝ) ≤ 1/2) (hb.trans hba).le
  have h2 := orbit11_tangent ha (by norm_num : (0:ℝ) ≤ 1/2) hb.le
  have h3 : c^α = (1/2:ℝ)^(α-1)*c*exp ((α-1)*log (2*c)) := by
    rw [rpow_def_of_pos hc,rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),
      log_mul (by norm_num) hc.ne',log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),
      log_one,←exp_log hc,log_exp,←exp_add,←exp_add]
    congr 1
    ring
  have h4 := mul_le_mul_of_nonneg_left (add_one_le_exp ((α-1)*log (2*c))) (mul_pos hm hc).le
  have h5 := mul_le_mul_of_nonneg_left (anchor11_tail_log hc hc') (mul_pos hm hβ).le
  have h6 : 2*(1/2:ℝ)^α = (1/2:ℝ)^(α-1) := by
    rw [rpow_sub (by norm_num : (0:ℝ)<1/2),rpow_one]
    ring
  have h7 := mul_lt_mul_of_pos_left (anchor11_tail_exp hβ (by linarith only [hu])) hm
  have h8 := congrArg (fun t : ℝ => α*(1/2:ℝ)^(α-1)*t) hs
  dsimp only at h8
  rw [mul_add,exp_add,←anchor11_power_exp,h6,
    show (1-α)*0.017 = -((α-1)*0.017) by ring]
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8]

variable {n : ℕ} {u : Fin n → ℝ} {i j k : Fin n}

theorem anchor11_upper (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law u)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hs : (positiveSupport u).card = 3) (hq : 21/4 ≤ log (u k/u j)) :
    entropy α u < log 2+0.017 := by
  have hk := hj.trans hjk
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hkj : k ≠ j := fun e => hjk.ne (congrArg u e.symm)
  have hs' := anchor11_support hj hjk hki hs
  have hn := sum_positiveSupport hp
  have hr : ∑ i ∈ positiveSupport u, u i ^ α = ∑ i, u i ^ α := by
    apply Finset.sum_filter_of_ne
    intro l _ hl
    by_contra! h
    have hu' := le_antisymm h (hp.1 l)
    exact hl (hu' ▸ Real.zero_rpow (by linarith only [ha] : α ≠ 0))
  rw [hs',Finset.sum_insert (by simp [hik,hij]),Finset.sum_insert (by simp [hkj]),
    Finset.sum_singleton,← add_assoc] at hn hr
  have hl := anchor11_exp189.trans (exp_le_exp.mpr hq)
  rw [exp_log (div_pos hk hj),le_div_iff₀ hj] at hl
  have hc : u j ≤ 1/378 := by linarith only [hl,hn,hki,hj]
  rw [entropy,div_lt_iff_of_neg (sub_neg.mpr ha),mul_comm,←exp_lt_exp,
    exp_log (power_sum_pos hp α),←hr]
  exact anchor11_tail_power ha hu hj hc hjk hki hn

end Selection
