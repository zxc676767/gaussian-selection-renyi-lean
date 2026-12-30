import CompactMargin
import SharpTail
import ThresholdReduction

/-! Two lower bounds on the first rate imply the strict comparison
even over short spans. Both intervals may individually collapse. -/
noncomputable section
open Real Selection
namespace SharpGap

theorem compact_model {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 < d+e) (hu : d+e ≤ 9/2) (hc : e+d/2 ≤ 143/40) :
    fall e (23/100*(47/10-e/2)) < rise d (23/100*(47/10-e-d/2)) := by
  apply lt_of_le_of_lt (fall_bound he _)
  apply lt_of_lt_of_le _ (rise_bound hd _)
  rw [div_lt_div_iff₀ (den_pos _) (den_pos _)]
  have h := compact_margin_pos (z := 143/40-e-d/2) hd (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hh := mul_pos hp h
  rw [← compact_margin_identity] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (by norm_num))

theorem compact_core {d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 < d+e) (hu : d+e ≤ 9/2) (hc : e+d/2 ≤ 143/40)
    (hs : 47/10-e-d/2 ≤ s) :
    fall e (23/100*(s+d/2+e/2)) < rise d (23/100*s) := by
  have h₁ := rise_increment hd (T := 23/100*(47/10-e-d/2)) (T' := 23/100*s)
    (by linarith) (by linarith)
  have h₂ := fall_increment he (U := 23/100*(47/10-e/2)) (U' := 23/100*(s+d/2+e/2))
    (by linarith) (by linarith)
  linarith only [h₁,h₂,compact_model hd he hp hu hc]

theorem compact_scalar {d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 < d+e) (hu : d+e ≤ 9/2) (hs : 47/10-e-d/2 ≤ s) (hs' : 9/8 ≤ s) :
    fall e (23/100*(s+d/2+e/2)) < rise d (23/100*s) := by
  rcases le_total (e+d/2) (143/40) with h|h
  · exact compact_core hd he hp hu h hs
  let a := 143/40-d/2
  have ha : 0 < a := by unfold a; linarith
  have hae : a ≤ e := by unfold a; linarith
  have hca : a+d/2 = 143/40 := by unfold a; ring
  have hr := compact_core hd ha.le (by linarith) (by linarith) hca.le (s := s) (by linarith)
  let A := 23/100*(s+d/2+a/2)
  have hA : 1/2 ≤ A := by unfold A;linarith
  have ht := fall_extend ha.le hae (A := A) (C := 23/200) (by linarith)
    (by norm_num) (by nlinarith)
  rw [show 23/100*(s+d/2+e/2) = A+23/200*(e-a) by unfold A;ring]
  exact ht.trans_lt hr

variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n}

theorem compact_rate_base {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 9/2) :
    9/8 ≤ gaussianOddsRate d := by
  have hl : 9/8 ≤ 2/√π := by
    rw [le_div_iff₀ (sqrt_pos.mpr pi_pos)]
    have ht : √π ≤ (16:ℝ)/9 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
    linarith
  rcases hd.eq_or_lt with h|h
  · subst d
    simpa [gaussianOddsRate] using hl
  rw [gaussianOddsRate, if_neg h.ne', le_div_iff₀ h]
  apply le_trans _ (gaussian_odds_cubic hd hu)
  unfold cubic
  linarith [mul_le_mul_of_nonneg_right hl hd,mul_nonneg
    (show 0 ≤ 2/√π by positivity) (pow_nonneg hd 3)]

theorem compact_rate_end (hp : Law p) (v : Fin n → ℝ) {a b c : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b) :
    gaussianM p v (-c) - (b-c) - (a-b)/2 ≤ secRate (gaussianJ p v) a b := by
  have h₁ := (secRate_bounds hp v hab).1
  have h₂ := (gaussianM_difference hp v).antitone (neg_le_neg hbc)
  have eq : gaussianM p v (-b) = deriv (gaussianJ p v) b / gaussianJ p v b := by
    rw [gaussianM,neg_neg]
  linarith

theorem terminal_secant (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (hij : v j ≤ v i) {c : ℝ} (hc : c ≤ v j) (hgap : c < v i)
    (hM : 47/10 ≤ gaussianM p v (-c)) {β : ℝ} (hb : 23/100 ≤ β) :
    let Y := fun t => (gaussianJ p v t) ^ β
    0 < divided Y (v i) (v j) - divided Y (v j) c := by
  rcases le_total (9/2) (v i-c) with h|h
  · exact large_gap_secant hp hi hj hne hij hc h hb
  have hd := sub_nonneg.mpr hij
  have he := sub_nonneg.mpr hc
  have hl := compact_rate_end hp v hij hc
  have hu := (compact_rate_base hd (by linarith)).trans (actual_rate_lower hp hi hj hne hij)
  have h' := compact_scalar hd he (by linarith) (by linarith) (by linarith) hu
  have ht := secRate_transfer hp v hij hc
  have hβ : 0 < (23:ℝ)/100 := by norm_num
  have hw := secant_beta hβ hb hd he
    ((fall_mono he (mul_le_mul_of_nonneg_left ht hβ.le)).trans_lt h')
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  dsimp only
  rw [rise_divided hJ hpos hij β, fall_divided hJ hpos hc β, sub_pos]
  exact mul_lt_mul_of_pos_left hw (rpow_pos_of_pos (hpos _) β)

end SharpGap

