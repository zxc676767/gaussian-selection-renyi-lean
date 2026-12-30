import EdgeActual
import MomentShortIntegral

/-! The six-cut estimate controls the score's second derivative
uniformly up to the middle level. -/
noncomputable section
open Real Set
namespace Selection

theorem edge_smooth {n : ℕ} {u c : Fin n → ℝ} {x b : ℝ}
    (hu : Law u) (hb : 0 < b) (hJ : gaussianJ u c (-x) = b)
    (hS : gaussianM u c x ≤ 3) (hb' : 1 ≤ 2190*b) :
    ∀ t ∈ Icc 0 x, deriv (deriv (gaussianM u c)) t ≤ 740 := by
  intro t ht
  have hlt : b ≤ gaussianJ u c (-t) :=
    hJ.symm.trans_le ((gaussianJ_strictMono hu c).monotone (neg_le_neg ht.2))
  have h3 : deriv (deriv (deriv (gaussianJ u c))) (-t) / gaussianJ u c (-t) ≤ 651 := by
    rw [div_le_iff₀ (hb.trans_le hlt)]
    have hU := (gaussianJ_third_cuts hu c (-t)).trans_le (short_third_cap_le u c (-t))
    linarith only [hU,hlt,hb']
  have hm := gaussianM_pos hu c t
  have hM := ((gaussianM_increasing hu c).monotone ht.2).trans hS
  have hc := mul_lt_mul_of_pos_left (gaussianM_deriv_lt_one hu c t) hm
  rw [gaussianM_second_formula hu]
  linarith only [h3,hM,hc,pow_pos hm 3]

end Selection
