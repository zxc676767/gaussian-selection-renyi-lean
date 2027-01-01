import Cut18Rank
import Rank8Elementary

/-! A uniform elementary tail estimate with a logarithmic correction. -/
noncomputable section
open Real Set
namespace Selection

def cut18Log (x : ℝ) := 2*log x - log (4*π*log x)

variable {x : ℝ}

theorem cut18_log_range (hx : 6 ≤ x) :
    cut18Log x ∈ Ioo 0 (2*log x) := by
  have hx' : 0 < x := by linarith
  have hlo : 1 < log x := (lt_log_iff_exp_lt hx').mpr (by linarith [exp_one_lt_d9])
  have hp : 1 < 4*π*log x := by nlinarith [pi_gt_three]
  have h6 : log 6 < 2 := by
    rw [log_lt_iff_lt_exp (by norm_num),show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hhi := log_le_sub_one_of_pos (div_pos hx' (by norm_num : (0:ℝ) < 6))
  rw [log_div hx'.ne' (by norm_num)] at hhi
  have hlt : 4*π*log x < x^2 := by
    calc
      _ < 16*log x := mul_lt_mul_of_pos_right (by linarith [pi_lt_four]) (by linarith)
      _ < x^2 := by nlinarith only [h6,hhi,hx,sq_nonneg (x-6)]
  have hu := log_lt_log (by linarith : 0 < 4*π*log x) hlt
  rw [log_pow,Nat.cast_ofNat] at hu
  exact ⟨sub_pos.mpr hu,sub_lt_self _ (log_pos hp)⟩

theorem cut18_log_exp (hx : 6 ≤ x) :
    exp (cut18Log x) = x^2/(4*π*log x) := by
  have hx' : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  rw [cut18Log,exp_sub,exp_log (by positivity),two_mul,exp_add,exp_log hx',pow_two]

theorem cut18_log_rank (hx : 6 ≤ x) :
    rankElementary (√(cut18Log x)) < x := by
  have hx' : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  obtain ⟨h₁,h₂⟩ := cut18_log_range hx
  have he : (rankElementary (√(cut18Log x)))^2 =
      cut18Log x * (2*π) * (x^2/(4*π*log x)) := by
    rw [rankElementary,mul_pow,mul_pow,sq_sqrt h₁.le,sq_sqrt (by positivity),
      pow_two (exp _),←exp_add,add_halves,cut18_log_exp hx]
  have hlt : (rankElementary (√(cut18Log x)))^2 < x^2 := by
    rw [he,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    convert mul_lt_mul_of_pos_right h₂ (show 0 < 2*π*x^2 by positivity) using 1 <;> ring
  nlinarith only [hx',hlt]

theorem cut18_log_radius (hx : 6 ≤ x) :
    rankR (1+9/cut18Log x-1) = √(cut18Log x) := by
  have hp := (cut18_log_range hx).1
  rw [add_comm (1:ℝ),add_sub_cancel_right,rankR,sqrt_div (by norm_num),
    show √(9:ℝ) = 3 by rw [show (9:ℝ) = 3^2 by norm_num,sqrt_sq (by norm_num)],div_div_eq_mul_div]
  ring

theorem cut18_log_dim {d : ℕ} (hd : 6 ≤ d) :
    cut18Dim (1+9/cut18Log d) ≤ d := by
  have hx : 6 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [cut18Dim,cut18_log_radius hx,add_comm]
  apply Nat.succ_le_of_lt
  exact_mod_cast (rank_index_bound (sqrt_nonneg (cut18Log d)) le_rfl).trans_lt
    (cut18_log_rank hx)

end Selection
