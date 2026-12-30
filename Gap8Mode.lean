import NearExtremaRegular

/-! Quantitative drift about the mode in the Mills coordinate. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {x z t : ℝ}

theorem gap8_mode (h0 : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) :
    ∃ z : ℝ, 0 ≤ z ∧ gaussianReverseSum p v (z-x) = millsL z := by
  obtain ⟨i,hi,hv⟩ := h0
  let b := gaussianReverseSum p v (0-x)
  have hb : millsL 0 ≤ b := by
    have hi' := mem_positiveSupport.mpr hi
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => gaussianOmega (0-x-v j))
      (fun j _ => (gaussianOmega_pos _).le) hi')
    change millsL 0 ≤ gaussianOmega (0-x-v i)
    rw [millsL,zero_add,hv]
    exact gaussianOmega_strictAnti.antitone (by linarith)
  have hb' := (millsL_pos _).le.trans hb
  have hc : Continuous (fun u => millsL u - gaussianReverseSum p v (u-x)) :=
    (continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt).sub
      ((reverse_continuous p v).comp (continuous_id.sub continuous_const))
  have he : gaussianReverseSum p v (b-x) ≤ b :=
    Finset.sum_le_sum fun j _ => gaussianOmega_strictAnti.antitone (by linarith)
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc hb' hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from
    ⟨sub_nonpos.mpr hb,sub_nonneg.mpr (he.trans (le_add_of_nonneg_right (gaussianOmega_pos b).le))⟩)
  exact ⟨z,hz.1,(sub_eq_zero.mp h).symm⟩

theorem gap8_center (hz : gaussianReverseSum p v (z-x) = millsL z) (t : ℝ) :
    (millsL t-millsL z)^2 ≤ (millsL t-millsL z)*(millsL t-gaussianReverseSum p v (t-x)) := by
  rcases le_total t z with h|h
  · have he : gaussianReverseSum p v (z-x) ≤ gaussianReverseSum p v (t-x) :=
      Finset.sum_le_sum fun j _ => gaussianOmega_strictAnti.antitone (by linarith)
    rw [sq]
    exact mul_le_mul_of_nonpos_left (sub_le_sub_left (hz ▸ he) _) (sub_nonpos.mpr (millsL_strict.monotone h))
  have he : gaussianReverseSum p v (t-x) ≤ gaussianReverseSum p v (z-x) :=
    Finset.sum_le_sum fun j _ => gaussianOmega_strictAnti.antitone (by linarith)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (he.trans_eq hz) _) (sub_nonneg.mpr (millsL_strict.monotone h))

theorem gap8_drift (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1/2 ≤ millsL (z-x))
    (t : ℝ) :
    let a := millsL t-millsL z
    (millsL z)/3*a^2 ≤ (1+a^2)*a*(millsL t-gaussianReverseSum p v (t-x)) := by
  let a := millsL t-millsL z
  let L := millsL z
  let H := gaussianReverseSum p v (t-x)
  have hl : 0 ≤ L := (millsL_pos _).le
  have hcore : 0 ≤ (1+a^2)*a*a := by
    rw [mul_assoc,← sq]
    positivity
  change L/3*a^2 ≤ (1+a^2)*a*(millsL t-H)
  rw [show millsL t-H = a+(L-H) by unfold a L;ring,mul_add]
  apply le_trans _ (le_add_of_nonneg_left hcore)
  rcases le_total t z with ht|ht
  · have ha : a ≤ 0 := sub_nonpos.mpr (millsL_strict.monotone ht)
    have hsum : (1-a/2)*L ≤ H := by
      unfold L
      rw [← hz]
      unfold H gaussianReverseSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have htang := long_omega_tangent (z-x-v i) (t-x-v i)
      rw [(gaussianOmega_deriv _).deriv] at htang
      have hu := hle.trans (millsL_strict.monotone ((le_sub_self_iff _).mpr (hv i (mem_positiveSupport.mp hi))))
      have ht' : t-z ≤ a := by
        unfold a millsL
        linarith! only [gaussianOmega_strictAnti.antitone ht]
      have hm : (t-z)*millsL (z-x-v i) ≤ a/2 := by
        apply (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)).trans
        rw [← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right ht' (by norm_num)
      unfold millsL at hm
      linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (z-x-v i)).le]
    have hm := mul_le_mul_of_nonpos_left (show L-H ≤ a*L/2 by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+a^2 by positivity) ha)
    apply le_trans _ hm
    linear_combination (1/6)*mul_nonneg hl (sq_nonneg a) + (1/2)*mul_nonneg hl (sq_nonneg (a^2))
  have ha : 0 ≤ a := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hsum : (1+a/2)*H ≤ L := by
    unfold L
    rw [← hz]
    unfold H gaussianReverseSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have htang := long_omega_tangent (t-x-v i) (z-x-v i)
    rw [(gaussianOmega_deriv _).deriv] at htang
    have hu := hle.trans (millsL_strict.monotone (show z-x ≤ t-x-v i by
      linarith! only [ht,hv i (mem_positiveSupport.mp hi)]))
    have ht' : a ≤ t-z := by
      unfold a millsL
      linarith! only [gaussianOmega_strictAnti.antitone ht]
    have hm : a/2 ≤ (t-z)*millsL (t-x-v i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht))
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right ht' (by norm_num)
    unfold millsL at hm
    linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (t-x-v i)).le]
  apply le_of_mul_le_mul_right _ (show 0 < 2+a by positivity)
  have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (1+a^2)*a by positivity)
  have hu : 2+a ≤ 3*(1+a^2) := by nlinarith! only [sq_nonneg (a-1/2)]
  linear_combination 2*hm + (1/3)*mul_le_mul_of_nonneg_left hu (mul_nonneg hl (sq_nonneg a))

end Selection
