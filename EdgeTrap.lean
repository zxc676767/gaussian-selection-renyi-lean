import EdgeActual
import ThresholdBetween
import Mathlib.Analysis.Convex.Slope

/-! A one-sided trapezoid bound from an upper second-derivative bound.
The auxiliary primitive avoids endpoint derivatives of the secant. -/
noncomputable section
open Set SharpGap
namespace Selection

theorem edge_trap_bound {F m : ℝ → ℝ} {x K : ℝ} (hx : 0 < x)
    (hf : ∀ t, HasDerivAt F (m t) t)
    (hm : Differentiable ℝ m) (hd : Differentiable ℝ (deriv m))
    (hk : ∀ t ∈ Icc 0 x, deriv (deriv m) t ≤ K) :
    x*(m x + m 0)-2*(F x-F 0) ≤ K*x^3/6 := by
  have h1 (s : ℝ) : HasDerivAt (fun t => m t - K*t^2/2) (deriv m s-K*s) s := by
    convert (hm s).hasDerivAt.sub ((((hasDerivAt_id' s).pow 2).const_mul K).div_const 2)
      using 1
    ring
  have h2 (s : ℝ) : HasDerivAt (fun t => deriv m t - K*t) (deriv (deriv m) s-K) s := by
    simpa only [mul_one] using
      (hd s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul K)
  have hc : ConcaveOn ℝ (Icc 0 x) (fun t => m t - K*t^2/2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt)
      (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => (h2 t).hasDerivWithinAt)
    exact fun t ht => sub_nonpos.mpr (hk t (interior_subset ht))
  let A := fun t => x*F t - x*m 0*t - (m x-m 0)*t^2/2 + K*x^2*t^2/4 - K*x*t^3/6
  let B := fun t => x*m t - x*m 0 - (m x-m 0)*t + K*x^2*t/2 - K*x*t^2/2
  have ha (s : ℝ) : HasDerivAt A (B s) s := by
    have hs := hasDerivAt_id' s
    have hq := hs.pow 2
    convert (((((hf s).const_mul x).sub (hs.const_mul (x*m 0))).sub
      ((hq.const_mul (m x-m 0)).div_const 2)).add
      ((hq.const_mul (K*x^2)).div_const 4)).sub
      (((hs.pow 3).const_mul (K*x)).div_const 6) using 1
    unfold B
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope A B hx
    (fun t _ => (ha t).continuousAt.continuousWithinAt) (fun t _ => ha t)
  have hch := hc.slope_anti_adjacent (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le)
    ht.1 ht.2
  rw [div_le_div_iff₀ (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)] at hch
  have hb : 0 ≤ B t := by unfold B; linarith only [hch]
  have ha' := (le_div_iff₀ (sub_pos.mpr hx)).mp (hb.trans_eq he)
  rw [zero_mul] at ha'
  apply le_of_mul_le_mul_left _ hx
  unfold A at ha'
  linarith only [ha']

theorem edge_trap {n : ℕ} {u c : Fin n → ℝ} {x p K : ℝ}
    (hu : Law u) (hx : 0 < x) (hl : logGap (gaussianJ u c) x = p)
    (hk : ∀ t ∈ Icc 0 x, deriv (deriv (gaussianM u c)) t ≤ K) :
    let S := gaussianM u c x
    let U := gaussianM u c 0
    p ≤ U*x + x^2/2 ∧ p ≤ S*x ∧ S*x ≤ p + x^2/2 ∧
      x*(S+U)-2*p ≤ K*x^3/6 := by
  have hz := logGap_zero _ (gaussianJ_pos hu c 0)
  have hneg := neg_neg_of_pos hx
  obtain ⟨h1,h2⟩ := secRate_bounds hu c hneg.le
  rw [secRate,if_neg hneg.ne,sub_neg_eq_add,zero_add] at h1 h2
  unfold logGap at hl
  rw [hl] at h1 h2
  have hp : p ≤ gaussianM u c x * x := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ u c)) (gaussianM u c)
      hx (fun t _ => (gaussianLogGap_deriv hu c t).continuousAt.continuousWithinAt)
      (fun t _ => gaussianLogGap_deriv hu c t)
    rw [show logGap (gaussianJ u c) x = p from hl,hz,sub_zero,sub_zero] at he
    exact (div_le_iff₀ hx).mp (he.symm.trans_le ((gaussianM_increasing hu c) ht.2).le)
  have ht := edge_trap_bound hx (gaussianLogGap_deriv hu c)
    (gaussianM_smooth hu c).1 (gaussianM_smooth hu c).2 hk
  rw [show logGap (gaussianJ u c) x = p from hl,hz,sub_zero] at ht
  refine ⟨?_,hp,?_,ht⟩
  · rw [gaussianM,neg_zero]
    linarith only [(div_le_iff₀ hx).mp h2]
  rw [gaussianM]
  linarith only [(le_div_iff₀ hx).mp (sub_le_iff_le_add.mpr h1)]

end Selection
