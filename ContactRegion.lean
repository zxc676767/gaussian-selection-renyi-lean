import GaussianSlope

/-! The only contacts that can obstruct the three-level bound occur
in an explicit bounded region depending on the order. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.four_localized (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    ∃ t : ℝ, 0 < t ∧ (α-1)*t^2 < 4 ∧ (α-1)*(m t)^2 < 1 ∧
      deriv m t = (α-1)*(m t)^2 ∧
      log (1+(α-1)*t*m t)/(α-1) ≤ logGap (gaussianJ p v) t ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t := by
  obtain ⟨t,ht,hc,hg,hd⟩ := hs.four_contact ha h4
  have hu := gaussianM_deriv_lt_one hs.law v t
  rw [hc] at hu
  refine ⟨t,ht,?_,hu,hc,hg,hd⟩
  have hsq := pow_le_pow_left₀ (half_pos ht).le (hs.half_gap t) 2
  linarith [mul_le_mul_of_nonneg_left hsq (sub_pos.mpr ha).le]

theorem PriceSolution.three_above_one_twentyfifth (hs : PriceSolution α h p v)
    (ha : 26/25 ≤ α)
    (hshort : ∀ t : ℝ, 0 < t → t < 10 → gaussianM p v t < 5 →
      deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2 →
      gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2 * (deriv (gaussianM p v) t)^2) :
    (positiveMasses p).card ≤ 3 := by
  by_contra! h4
  obtain ⟨t,ht,_,hu,hc,_,hd⟩ := hs.four_localized (by linarith) h4
  have hm : gaussianM p v t < 5 := by
    by_contra! he
    have hb : 25 ≤ (gaussianM p v t)^2 := by nlinarith
    linarith [mul_le_mul (show (1:ℝ)/25 ≤ α-1 by linarith) hb (by norm_num) (by linarith)]
  exact (not_lt_of_ge hd) (hshort t ht (by linarith [hs.half_gap t]) hm hc)

end Selection
