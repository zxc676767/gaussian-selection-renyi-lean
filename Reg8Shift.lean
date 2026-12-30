import Reg8Uniform
import Reg8Face

/-! The dimension-free third moment controls the final trapezoid,
including vanishing lower mass separation. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {x y q β S V p : ℝ}

theorem reg8_shift (hu : Law u) (c : Fin n → ℝ) (x : ℝ) (hy : 0 < y)
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    y*(gaussianM u c x+gaussianM u c (x+y))-2*q ≤ y^3 := by
  let F := fun s => logGap (gaussianJ u c) (x+s)
  let g := fun s => gaussianM u c (x+s)
  have h (s : ℝ) : HasDerivAt F (g s) s := by
    simpa only [F,g,Function.comp_def,mul_one] using
      (gaussianLogGap_deriv hu c (x+s)).comp s ((hasDerivAt_id' s).const_add x)
  have hd (s : ℝ) : HasDerivAt g (deriv (gaussianM u c) (x+s)) s := by
    simpa only [g,Function.comp_def,mul_one] using
      (((gaussianM_smooth hu c).1 (x+s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x))
  have he : deriv g = fun s => deriv (gaussianM u c) (x+s) := funext fun s => (hd s).deriv
  have hd' (s : ℝ) : HasDerivAt (deriv g) (deriv (deriv (gaussianM u c)) (x+s)) s := by
    rw [he]
    simpa only [Function.comp_def,mul_one] using
      (((gaussianM_smooth hu c).2 (x+s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x))
  have ht := edge_trap_bound hy h (fun s => (hd s).differentiableAt)
    (fun s => (hd' s).differentiableAt) (K := 6) (by
      intro s _
      rw [(hd' s).deriv]
      linarith only [gaussianM_second_reg8 hu c (x+s)])
  unfold g F at ht
  rw [add_zero,hq] at ht
  linarith only [ht]

theorem reg8_left_ratio (hb : 0 < β) (hx : 0 < x) (hy : 0 < y)
    (hS : 0 < S) (hSq : y*S ≤ q) (hp : p ≤ S*x) (hgap : 0.003 < β*p) :
    y/x ≤ 400*(β*q) := by
  rw [div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hS
  have he : 0.003 ≤ β*(S*x) := hgap.le.trans (mul_le_mul_of_nonneg_left hp hb.le)
  linarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ β*(S*x) by positivity),
    mul_le_mul_of_nonneg_left he (mul_pos hy hS).le,mul_pos hy hS]

theorem reg8_small_score (hb : 0 < β) (hS : 0 < S) (hV : 0 < V)
    (hSq : y*S ≤ q) (hVq : y*V ≤ 3*q) (hspan : V-S ≤ y)
    (hhigh : 1.07 < β*V^2) (hz : β*q ≤ 0.005) : 1.05 ≤ β*S^2 := by
  have hd : V^2-S^2 ≤ 4*q := by
    linarith only [mul_le_mul_of_nonneg_right hspan (add_pos hV hS).le,hSq,hVq]
  linarith only [hhigh,hz,mul_le_mul_of_nonneg_left hd hb.le]

theorem reg8_last_cap (hu : Law u) (c : Fin n → ℝ) (x : ℝ) (hy : 0 < y)
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    q ≤ y*gaussianM u c (x+y) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ u c)) (gaussianM u c)
    (lt_add_of_pos_right x hy)
    (fun t _ => (gaussianLogGap_deriv hu c t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianLogGap_deriv hu c t)
  rw [hq,add_sub_cancel_left] at he
  rw [mul_comm]
  exact (div_le_iff₀ hy).mp (he.symm.trans_le ((gaussianM_increasing hu c) hz.2).le)

end Selection
