import Reg8Face
import Reg8Entropy

/-! A two-level theorem on the full order-dependent entropy region
above an exponentially small boundary. The global version has no
differentiability, curvature, certificate or price assumptions. -/
noncomputable section
open Set Real Filter Topology
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.reg8_two (hs : PriceSolution α h u c)
    (ha : 1 < α) (hlow : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250)
    (hfloor : α/(α-1)*(((positiveSupport u).card:ℝ)*exp (-(0.003/(α-1)))) ≤ h)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,hk,hki,hd,hm⟩ := hs.reg8_obstruction ha hlow hmin h3
  exact not_le.mpr (reg8_entropy_bound hs.law ha hk hki hd hm)
    (hfloor.trans_eq hs.level.symm)

theorem gaussian_reg8_two (ha : 1 < α) (hu : Law u) (he : entropy α u = h)
    (hlow : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250)
    (hfloor : α/(α-1)*(((positiveSupport u).card:ℝ)*exp (-(0.003/(α-1)))) ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  obtain ⟨c,hs⟩ := min_solution ha hu he hm
  refine hs.reg8_two ha hlow hfloor ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_reg8_dimension (ha : 1 < α) (hu : Law u) (he : entropy α u = h)
    (hlow : (α-1)*(2+8/3*log (2*(n:ℝ))) ≤ 1/250)
    (hfloor : α/(2*(α-1))*exp (-(0.0015/(α-1))) ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  have hb := sub_pos.mpr ha
  have ha0 := zero_lt_one.trans ha
  have hpos : 0 < ((positiveSupport u).card:ℝ) := by exact_mod_cast support_pos hu
  have hN : ((positiveSupport u).card:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show (positiveSupport u).card ≤ n by
      simpa using Finset.card_le_univ (positiveSupport u))
  have hlog := log_le_log (show 0 < 2*((positiveSupport u).card:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left hN (by norm_num))
  have hlow' : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250 := by
    linarith only [hlow,mul_le_mul_of_nonneg_left hlog hb.le]
  refine gaussian_reg8_two ha hu he hlow' (le_trans ?_ hfloor) hm
  have hle : log (2*((positiveSupport u).card:ℝ)) ≤ 0.0015/(α-1) := by
    apply (le_div_iff₀ hb).mpr
    linarith only [hb,hlow']
  have hpow := exp_le_exp.mpr hle
  rw [exp_log (by positivity)] at hpow
  have heq : exp (0.0015/(α-1)) * exp (-(0.003/(α-1))) = exp (-(0.0015/(α-1))) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← heq,show α/(2*(α-1)) = α/(α-1)/2 by rw [div_div, mul_comm (α-1)]]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
    (exp_pos (-(0.003/(α-1)))).le) (div_pos ha0 hb).le]

end Selection



