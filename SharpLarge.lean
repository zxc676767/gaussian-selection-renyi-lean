import SharpTail

/-! The two rays in the large-gap comparison. The lower bounds on
the Gaussian two-label score are isolated from all scalar arithmetic. -/
noncomputable section
open Real
namespace SharpGap

theorem long_rise {w T C : ℝ} (hw : 1 ≤ w) (hc : 0 ≤ C) (hc' : C ≤ 233/100)
    (ht : 8/5 + C/2*(w^2-1) ≤ w*T) :
    T+C*w < rise w T := by
  have hw' : 0 < w := by linarith
  have hp : (493:ℝ)/100 < exp (8/5) := by
    apply lt_of_lt_of_le _ (pade_exp _)
    norm_num [num, den]
  have hu : 0 ≤ C*(w^2-1) := mul_nonneg hc (by nlinarith)
  have hx : 0 ≤ w*T-8/5 := by linarith
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (w*T-8/5)) (exp_pos (8/5)).le
  rw [← exp_add, show 8/5 + (w*T-8/5) = w*T by ring] at he
  rw [rise, if_neg hw'.ne', lt_div_iff₀ hw']
  linarith [mul_lt_mul_of_pos_right hp (show 0 < w*T-8/5+1 by linarith)]

theorem large_scaled {w y T C : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) (hs : 1 ≤ w+y)
    (hc : 2 ≤ C) (hc' : C ≤ 233/100)
    (hshort : w ≤ 1 → lowerT w ≤ T)
    (hlong : 1 ≤ w → 8/5 + C/2*(w^2-1) ≤ w*T) :
    fall y (T+C*(w+y)) < rise w T := by
  have hc0 : 0 ≤ C := by linarith
  have hc2 : 2*C ≤ C^2 := by nlinarith
  rcases le_total w 1 with h|h
  · have ht : 0 ≤ T := le_trans (by unfold lowerT; positivity) (hshort h)
    have h₁ := fall_extend (sub_nonneg.mpr h) (show 1-w ≤ y by linarith)
      (show 0 ≤ T+C by positivity) hc0 (by nlinarith)
    rw [show T+C*(w+y) = T+C+C*(y-(1-w)) by ring]
    exact h₁.trans_lt (scaled_strict hw h (hshort h) hc')
  · have hp : 0 < w*T := by
      have := mul_nonneg hc0 (show 0 ≤ w^2-1 by nlinarith)
      linarith [hlong h]
    have ht := pos_of_mul_pos_right hp hw
    have hA : C ≤ T+C*w := by nlinarith
    have h₁ := fall_extend (a := 0) le_rfl hy (show 0 ≤ T+C*w by positivity)
      hc0 (hc2.trans (pow_le_pow_left₀ hc0 hA _))
    rw [show T+C*(w+y) = T+C*w+C*(y-0) by ring]
    apply lt_of_le_of_lt h₁
    simpa [fall] using long_rise h hc0 hc' (hlong h)


theorem cubic_to_scaled {d s : ℝ}
    (h : (2 / √π) * (1+11*d^2/600) ≤ s) :
    lowerT (d/(9/2)) ≤ (23/100)*(9/2)*s := by
  have hs : √π ≤ (1773:ℝ)/1000 := by
    apply (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    linarith [pi_lt_d4]
  have hb : (2000:ℝ)/1773 ≤ 2/√π := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr pi_pos)]
    linarith
  have he := (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1+11*d^2/600)).trans h
  unfold lowerT
  linarith [sq_nonneg d]

theorem rise_scale (x s : ℝ) :
    rise (x/(9/2)) ((9/2)*s) = (9/2) * rise x s := by
  have hx : x/(9/2) = 0 ↔ x = 0 := by constructor <;> intro h <;> linarith
  simp only [rise, hx, show x/(9/2)*(9/2*s) = x*s by ring]
  split <;> ring

theorem fall_scale (x s : ℝ) :
    fall (x/(9/2)) ((9/2)*s) = (9/2) * fall x s := by
  have hx : x/(9/2) = 0 ↔ x = 0 := by constructor <;> intro h <;> linarith
  simp only [fall, hx, show x/(9/2)*(9/2*s) = x*s by ring]
  split <;> ring

/-- Exactly the comparison in outergap, including d = 0 and e = 0. -/
theorem outergap {d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hde : 9/2 ≤ d+e)
    (hshort : d ≤ 9/2 → (2 / √π) * (1+11*d^2/600) ≤ s)
    (hlong : 9/2 ≤ d → 8/5 / (23/100) + (d^2-(9/2)^2)/4 ≤ d*s) :
    fall e ((23/100)*(s+d/2+e/2)) < rise d ((23/100)*s) := by
  have h := large_scaled (w := d/(9/2)) (y := e/(9/2))
    (T := (23/100)*(9/2)*s) (C := 1863/800)
    (by positivity) (by positivity) (by linarith) (by norm_num) (by norm_num)
    (fun hw => cubic_to_scaled (hshort (by linarith)))
    (fun hw => by linarith [hlong (by linarith)])
  rw [show (23/100)*(9/2)*s+(1863/800)*(d/(9/2)+e/(9/2)) =
      (9/2)*((23/100)*(s+d/2+e/2)) by ring,
    show (23/100)*(9/2)*s = (9/2)*((23/100)*s) by ring,
    fall_scale, rise_scale] at h
  linarith

end SharpGap
