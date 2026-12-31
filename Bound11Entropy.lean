import TriadThreshold
import RenyiLaw

noncomputable section
open Set Real Filter
open scoped Topology
namespace Selection

open Finset

theorem bound11_log {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (√x-√t)^2 + x - t ≤ x*(log x - log t) := by
  have hh (s : ℝ) (hs : 0 < s) : exp (log s/2) = √s := by
    rw [sqrt_eq_rpow,rpow_def_of_pos hs]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log t/2-log x/2)) hx.le
  rw [exp_sub,hh t ht,hh x hx] at h
  have he : x*(√t/√x) = √x*√t := by
    rw [← mul_div_assoc,div_eq_iff (sqrt_pos.mpr hx).ne']
    nlinarith only [congrArg (fun z => z*√t) (sq_sqrt hx.le)]
  rw [mul_add,mul_one,he] at h
  nlinarith only [h,sq_sqrt hx.le,sq_sqrt ht.le]

theorem bound11_log_power {x z α : ℝ} (hx : 0 < x) (hz : 0 < z) :
    x*((α-1)*log x-log z)+x ≤ x^α/z := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((α-1)*log x-log z)) hx.le
  rw [mul_add,mul_one,exp_sub,exp_log hz,← mul_div_assoc,
    show (α-1)*log x = log x*α-log x by ring,exp_sub,exp_log hx,mul_div_cancel₀ _ hx.ne',
    ← rpow_def_of_pos hx] at h
  rw [show (α-1)*log x = log x*α-log x by ring]
  exact h

variable {n : ℕ} {p : Fin n → ℝ} {α h : ℝ}

theorem bound11_hellinger (hp : Law p) (ha : 1 < α) :
    (∑ i ∈ positiveSupport p, (√(p i) - √(((positiveSupport p).card : ℝ)⁻¹))^2) ≤
      log (positiveSupport p).card - entropy α p := by
  let r : ℝ := (positiveSupport p).card
  have hr : 0 < r := Nat.cast_pos.mpr (support_pos hp)
  let z := ∑ i, p i ^ α
  have hz : 0 < z := power_sum_pos hp α
  have hz' : (∑ i ∈ positiveSupport p, p i ^ α) = z := by
    unfold z positiveSupport
    apply sum_filter_of_ne
    intro i _ hi
    exact lt_of_le_of_ne (hp.1 i) fun h => hi (by rw [← h, Real.zero_rpow (by linarith : α ≠ 0)])
  have H (i) (hi : i ∈ positiveSupport p) :
      (α-1)*((√(p i)-√(r⁻¹))^2+p i-r⁻¹) ≤
        p i*((α-1)*log r+log z)+(p i)^α/z-p i := by
    have h := mul_le_mul_of_nonneg_left
      (bound11_log (mem_positiveSupport.mp hi) (inv_pos.mpr hr)) (sub_nonneg.mpr ha.le)
    rw [log_inv] at h
    linarith only [h,bound11_log_power (α := α) (mem_positiveSupport.mp hi) hz]
  have hh := Finset.sum_le_sum H
  rw [← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_sub_distrib,sum_add_distrib,← sum_div,← Finset.sum_mul,hz',sum_positiveSupport hp,
    div_self hz.ne',show ((positiveSupport p).card:ℝ)*r⁻¹=1 from mul_inv_cancel₀ hr.ne'] at hh
  unfold entropy
  rw [le_sub_comm,div_le_iff_of_neg (sub_neg.mpr ha)]
  unfold z r at hh
  linarith only [hh]

end Selection
