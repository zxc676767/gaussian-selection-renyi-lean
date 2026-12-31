import Inter11Balance
import Inter11Ladder

noncomputable section
open Real Set Profiles
namespace Selection

open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 700000 in
theorem inter11_fixed_phi (x : ℝ) {a : ℝ} (ha : a = 1.25) :
    gaussianPhi x ≤ 0.28*exp (a*x+a^2/2) := by
  subst a
  have hb : 1.25 ≤ gaussianOmega (-0.7) := by
    by_contra! hbad
    have h1 := millsQ_pos (-0.7)
    have h2 := millsL_pos (-0.7)
    have h3 := gaussianOmega_pos (-0.7)
    have h4 : millsL (-0.7) ≤ 0.55 := by unfold millsL;linarith only [hbad]
    have h5 : millsL (-0.7)+gaussianOmega (-0.7) ≤ 1.8 := by linarith only [hbad,h4]
    unfold millsQ millsV at h1
    linarith only [h1,mul_le_mul h4 h5 (add_pos h2 h3).le (by norm_num)]
  have hp (u : ℝ) (hu : -0.7 ≤ u) :
      gaussianPDFReal 0 1 u ≤ 0.35*exp (1.25*u+1.25^2/2) := by
    rw [strong_pdf_id]
    have hh := exp_le_exp.mpr (show 0.15+(-(u^2)/2) ≤ 1.25*u+1.25^2/2 by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.55)
        (by linarith only [hu] : 0.55 ≤ u+1.25) 2])
    rw [exp_add] at hh
    linarith only [hh,exp_pos (-(u^2)/2),
      mul_le_mul_of_nonneg_right strong_omega_zero.2.le (exp_pos (-(u^2)/2)).le,
      mul_le_mul_of_nonneg_right (add_one_le_exp 0.15) (exp_pos (-(u^2)/2)).le]
  have h0 : gaussianPhi (-0.7) ≤ 0.28*exp (1.25*(-0.7)+1.25^2/2) := by
    have ht := mul_le_mul_of_nonneg_left hb (gaussianPhi_pos (-0.7)).le
    rw [gaussianPhi_mul_omega] at ht
    linarith only [ht,hp (-0.7) le_rfl]
  rcases lt_trichotomy x (-0.7) with h|h|h
  · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun u => log (gaussianPhi u))
      gaussianOmega h
      (fun u _ => ((gaussianPhi_deriv u).log (gaussianPhi_pos _).ne').continuousAt.continuousWithinAt)
      (fun u _ => (gaussianPhi_deriv u).log (gaussianPhi_pos _).ne')
    have hu := hb.trans (gaussianOmega_strictAnti.antitone hs.2.le)
    rw [he,le_div_iff₀ (sub_pos.mpr h)] at hu
    have ht := log_le_log (gaussianPhi_pos _) h0
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
    rw [← log_le_log_iff (gaussianPhi_pos _) (by positivity),log_mul (by norm_num)
      (exp_pos _).ne',log_exp]
    linarith only [hu,ht]
  · subst x; exact h0
  let F := fun u => 0.28*exp (1.25*u+1.25^2/2)-gaussianPhi u
  let g := fun u => 0.35*exp (1.25*u+1.25^2/2)-gaussianPDFReal 0 1 u
  have hd (u : ℝ) : HasDerivAt F (g u) u := by
    convert (((((hasDerivAt_id' u).const_mul 1.25).add_const (1.25^2/2)).exp).const_mul
      0.28).sub (gaussianPhi_deriv u) using 1
    unfold g
    ring
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F g h
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have hs' : 0 ≤ g s := sub_nonneg.mpr (hp s hs.1.le)
  rw [he,le_div_iff₀ (sub_pos.mpr h)] at hs'
  unfold F at hs'
  linarith only [h0,hs']

theorem inter11_fixed_cone {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n}
    (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : ℝ}
    (hsum : 2*(v j+y) = v i+v k) {a : ℝ} (ha : a = 1.25) :
    gaussianJ p v (v j) ≤ (0.28)^2*exp (3*a^2-2*a*y) := by
  let b := (0.28)^2*exp (3*a^2-2*a*y)
  have he (t : ℝ) : gaussianPDFReal 0 1 (t-v j)*(0.28*exp (a*(t-v j-y)+a^2/2))^2 =
      b * gaussianPDFReal (v j+2*a) 1 t := by
    simp only [b,gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_pow]
    rw [sq (exp _)]
    have he' : exp (-((t-v j)^2)/2)*(exp (a*(t-v j-y)+a^2/2) * exp (a*(t-v j-y)+a^2/2)) =
        exp (3*a^2-2*a*y)*exp (-((t-(v j+2*a))^2)/2) := by
      rw [←exp_add,←exp_add,←exp_add]
      congr 1
      ring
    linear_combination ((√(2*π))⁻¹*(0.28)^2)*he'
  change gaussianJ p v (v j) ≤ b
  have hint := (integrable_gaussianPDFReal (v j+2*a) 1).const_mul b
  refine le_trans ?_ (show (∫ t, b*gaussianPDFReal (v j+2*a) 1 t) ≤ b by
    rw [integral_mul_left,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one])
  apply integral_mono (gaussianJ_kernel_integrable hp v _) hint
  intro t
  have hmi := Finset.mem_erase.mpr ⟨hij,mem_positiveSupport.mpr hi⟩
  have hmk : k ∈ ((positiveSupport p).erase j).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_erase.mpr ⟨hjk.symm,mem_positiveSupport.mpr hk⟩⟩
  refine le_trans ?_ (he t).le
  change gaussianK p v t * gaussianOmega (t-v j) ≤ _
  rw [gaussianK_mul_omega hj,← Finset.mul_prod_erase _ _ hmi,
    ← Finset.mul_prod_erase _ _ hmk,←mul_assoc (gaussianPhi (t-v i))]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply le_trans (mul_le_of_le_one_right
    (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).le
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)))
  refine (mul_le_mul (inter11_fixed_phi _ ha) (inter11_fixed_phi _ ha)
    (gaussianPhi_pos _).le (by positivity)).trans_eq ?_
  rw [sq (0.28*exp _),mul_mul_mul_comm (0.28) (exp _) (0.28) (exp _),mul_mul_mul_comm (0.28) (exp _) (0.28) (exp _)]
  rw [←exp_add,←exp_add]
  have hxy : a*(t-v i)+a^2/2+(a*(t-v k)+a^2/2) =
      a*(t-v j-y)+a^2/2+(a*(t-v j-y)+a^2/2) := by
    linarith only [congrArg (a*·) hsum]
  rw [hxy]

end Selection
