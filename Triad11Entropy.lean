import RenyiLaw

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Finset
variable {n : ℕ} {u : Fin n → ℝ} {α h : ℝ}

theorem triad11_kl_term {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    p-1/3+(p-1/3)^2/3 ≤ p*(log 3+log p) := by
  let z := √(3*p)
  have hz : 0 < z := sqrt_pos.mpr (by positivity)
  have e : z^2 = 3*p := sq_sqrt (by positivity)
  have hz' : z ≤ 2 := by nlinarith only [e,hu]
  have hl : 2*log z = log 3+log p := by
    rw [← log_mul (by norm_num) hp.ne',← e,log_pow]
    norm_num
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at hh
  have hv : (p-1/3)^2 ≤ (z-1)^2 := by
    have h1 : (z+1)^2 ≤ 9 := by nlinarith only [hz,hz']
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (z-1))
    rw [show p = z^2/3 by linarith only [e]]
    linarith only [h2]
  have h3 := mul_le_mul_of_nonneg_left hh hp.le
  have h4 : p*z⁻¹ = z/3 := by
    rw [← div_eq_mul_inv,div_eq_iff hz.ne']
    linarith only [e]
  rw [← hl]
  linarith only [h3,h4,hv,e]

theorem triad11_renyi_term {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (ha : 1 < α) (h : ℝ) :
    p+(α-1)*(p*(h-log 3)+(p-1/3)+(p-1/3)^2/3) ≤ exp ((α-1)*h)*p^α := by
  have h0 := mul_le_mul_of_nonneg_left (add_one_le_exp ((α-1)*(log p+h))) hp.le
  have he : p*exp ((α-1)*(log p+h)) = exp ((α-1)*h)*p^α := by
    rw [rpow_def_of_pos hp,← exp_add]
    conv_lhs => lhs; rw [← exp_log hp]
    rw [← exp_add]
    congr 1
    ring
  rw [he] at h0
  linarith only [h0,mul_le_mul_of_nonneg_left (triad11_kl_term hp hu) (sub_pos.mpr ha).le]

theorem triad11_entropy (hp : Law u) (hs : (positiveSupport u).card = 3)
    (ha : 1 < α) (he : entropy α u = h) {i : Fin n} (hi : 0 < u i) :
    (u i-1/3)^2 ≤ 3*(log 3-h) := by
  have h1 := sum_le_sum (s := positiveSupport u) fun i hi =>
    triad11_renyi_term (mem_positiveSupport.mp hi) (law_le_one hp i) ha h
  have h2 : ∑ i ∈ positiveSupport u, (u i)^α = ∑ i, (u i)^α := by
    apply sum_filter_of_ne
    intro i _ hh
    by_contra hn
    have hz := le_antisymm (not_lt.mp hn) (hp.1 i)
    exact hh (hz ▸ Real.zero_rpow (by linarith : α ≠ 0))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,sum_sub_distrib,
    sum_const,nsmul_eq_mul,hs,sum_positiveSupport hp,← mul_sum,h2,
    (entropy_fiber_eq_power hp ha h).mp he,← exp_add,
    show (α-1)*h+(1-α)*h = 0 by ring,exp_zero,← sum_div] at h1
  push_cast at h1
  have ht := single_le_sum (s := positiveSupport u) (f := fun j => (u j-1/3)^2)
    (fun j _ => sq_nonneg _) (mem_positiveSupport.mpr hi)
  change (u i-1/3)^2 ≤ ∑ j ∈ positiveSupport u, (u j-1/3)^2 at ht
  have h3 := nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right (1:ℝ)).mp h1) (sub_pos.mpr ha)
  linarith only [h3,ht]

end Selection
