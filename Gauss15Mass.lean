import Gauss15Stretch
import Min12Level

noncomputable section
open Complex Set Filter MeasureTheory
namespace Selection

theorem gauss15_zone_swap {a b : ℂ} (h : Gauss15Zone a b) :
    Gauss15Zone b a := by
  refine ⟨h.2.1,h.1,?_,?_⟩
  · rw [←neg_sub b a,neg_re,abs_neg]
    exact h.2.2.1
  linarith only [h.2.2.2]

theorem gauss15_length {a b : ℂ} (h : Gauss15Zone a b) : |a.im|+|b.im| ≤ 2.82 := by
  nlinarith [h.2.2.2,sq_nonneg (b.im-a.im),_root_.sq_abs a.im,_root_.sq_abs b.im,
    sq_nonneg (|a.im|-|b.im|)]

def gauss15Flow (a b : ℂ) (s : ℝ) :=
  (a.im*I)*gauss15Edge (gauss15Step a s) (gauss15Step b s)+
    (b.im*I)*gauss15Edge (gauss15Step b s) (gauss15Step a s)

theorem gauss15_flow {a b : ℂ} (h : Gauss15Zone a b) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖gauss15Flow a b s‖ ≤ 1.2*(1+s) := by
  unfold gauss15Flow
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (gauss15_edge_step h hs) (_root_.abs_nonneg _))
    (mul_le_mul_of_nonneg_left (gauss15_edge_step (gauss15_zone_swap h) hs)
      (_root_.abs_nonneg _))).trans ?_
  rw [←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [gauss15_length h]) (by linarith only [hs.1])

theorem gauss15_eval (a b : ℂ) :
    (∫ t in (0:ℝ)..1, gauss15Flow a b t) = gauss15P a b - (tri8Prob a.re b.re:ℂ) := by
  have hc (z : ℂ) : Continuous (gauss15Step z) := by unfold gauss15Step; fun_prop
  have hi : Continuous (gauss15Flow a b) :=
    (continuous_const.mul (gauss15_edge_continuous (hc a) (hc b))).add
      (continuous_const.mul (gauss15_edge_continuous (hc b) (hc a)))
  have h (z w : ℂ) : HasDerivAt (fun r : ℂ => (z.re:ℂ)+z.im*I*r) (z.im*I) w := by
    simpa only [mul_one] using
      (((hasDerivAt_id' w).const_mul ((z.im:ℂ)*I)).const_add (z.re:ℂ))
  have hd (t : ℝ) : HasDerivAt (fun s => gauss15P (gauss15Step a s) (gauss15Step b s))
      (gauss15Flow a b t) t :=
    (gauss15_p_deriv (h a) (h b) (t:ℂ)).comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp [gauss15Step,gauss15_p_real]

theorem gauss15_upper {a b : ℂ} (h : Gauss15Zone a b) : ‖gauss15P a b‖ ≤ 2.8 := by
  have hr : ‖(tri8Prob a.re b.re:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,_root_.abs_of_pos (by rw [←tri8_mass_eval]; exact tri8_mass_pos _ _)]
    simpa only [min12A,show a.re+(b.re-a.re) = b.re by ring] using min12_A_bound a.re (b.re-a.re)
  have he : (∫ s in (0:ℝ)..1, 1.2*(1+s)) = 1.8 := by
    have hd (s : ℝ) : HasDerivAt (fun x : ℝ => 1.2*(x+x^2/2)) (1.2*(1+s)) s := by
      convert ((hasDerivAt_id' s).add (((hasDerivAt_id' s).pow 2).div_const 2)).const_mul 1.2 using 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((show Continuous (fun s : ℝ => 1.2*(1+s)) by fun_prop).intervalIntegrable _ _)]
    norm_num
  have h1 : ‖gauss15P a b - (tri8Prob a.re b.re:ℂ)‖ ≤ 1.8 := by
    rw [←gauss15_eval]
    have hle : ∀ᵐ s ∂volume.restrict (uIoc (0:ℝ) 1), ‖gauss15Flow a b s‖ ≤ 1.2*(1+s) := by
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact gauss15_flow h (Ioc_subset_Icc_self hs)
    refine (intervalIntegral.norm_integral_le_of_norm_le hle
      ((show Continuous (fun s : ℝ => 1.2*(1+s)) by fun_prop).intervalIntegrable _ _)).trans ?_
    rw [he,_root_.abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1.8)]
  linarith only [norm_sub_norm_le (gauss15P a b) (tri8Prob a.re b.re:ℂ),hr,h1]

end Selection