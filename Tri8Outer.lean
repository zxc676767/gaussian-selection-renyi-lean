import Tri8Pade
import Tri8Fisher
import ThresholdReduction

/-! For three positive labels every gap at least 18/5 is certified,
including an upper or a lower tie. The offsets need not solve the
pricing equations. -/
noncomputable section
open Real SharpGap
namespace Selection

theorem tri8_scaled_rate {d s : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 9/2)
    (hs : gaussianOddsRate d ≤ s) :
    tri8T (d/(18/5)) ≤ (18/5)*((23/100)*s) := by
  have h : (2/√π)*(1+11*d^2/600) ≤ s := by
    rcases hd.eq_or_lt with hz|hp
    · subst d
      simpa [gaussianOddsRate] using hs
    rw [gaussianOddsRate,if_neg hp.ne'] at hs
    apply le_trans _ hs
    rw [le_div_iff₀ hp]
    have hc := gaussian_odds_cubic hd hd'
    unfold cubic at hc
    linarith only [hc]
  have hb : √π ≤ (1773:ℝ)/1000 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    linarith only [pi_lt_d4]
  have hr : (2000:ℝ)/1773 ≤ 2/√π := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr pi_pos)]
    linarith only [hb]
  have hh := (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+11*d^2/600)).trans h
  unfold tri8T
  linarith only [hh,sq_nonneg d]

theorem tri8_rise (x s : ℝ) : rise (x/(18/5)) ((18/5)*s) = (18/5)*rise x s := by
  have hx : x/(18/5) = 0 ↔ x = 0 := by constructor <;> intro h <;> linarith
  simp only [rise,hx,show x/(18/5)*(18/5*s)=x*s by ring]
  split <;> ring

theorem tri8_fall (x s : ℝ) : fall (x/(18/5)) ((18/5)*s) = (18/5)*fall x s := by
  have hx : x/(18/5) = 0 ↔ x = 0 := by constructor <;> intro h <;> linarith
  simp only [fall,hx,show x/(18/5)*(18/5*s)=x*s by ring]
  split <;> ring

theorem tri8_scalar {d e s t : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hd' : d ≤ 9/2) (hg : 18/5 ≤ d+e)
    (hs : gaussianOddsRate d ≤ s) (ht : t ≤ s+(d+e)/3) :
    fall e ((23/100)*t) < rise d ((23/100)*s) := by
  have h := tri8_scaled (w := d/(18/5)) (y := e/(18/5)) (by positivity)
    (by linarith only [hd']) (by positivity) (by linarith only [hg])
    (tri8_scaled_rate hd hd' hs)
  have hl : (18/5)*(23/100*t) ≤ 18/5*(23/100*s) + (d/(18/5)+e/(18/5)) := by
    linarith only [ht,hg]
  have hu := (fall_mono (by positivity : 0 ≤ e/(18/5)) hl).trans_lt h
  rw [tri8_rise,tri8_fall] at hu
  linarith only [hu]

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {α : ℝ}

theorem tri8_outer (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hne : i ≠ j)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) (hgap : 18/5 ≤ v i - v k)
    (ha : 123/100 ≤ α) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  rcases le_total (9/2) (v i-v k) with h|h
  · exact large_gap_secant hp hi hj hne hij hjk h (by linarith only [ha] : 23/100 ≤ α-1)
  have hd := sub_nonneg.mpr hij
  have he := sub_nonneg.mpr hjk
  have hs := actual_rate_lower hp hi hj hne hij
  have ht := tri8_score_transfer hp hn hk le_rfl hij hjk
  have hh := tri8_scalar hd he (by linarith only [h,hjk]) (by linarith only [hgap]) hs
    (t := secRate (gaussianJ p v) (v j) (v k)) (by linarith only [ht])
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  unfold scorePower
  rw [rise_divided hJ hpos hij (α-1),fall_divided hJ hpos hjk (α-1),sub_pos]
  exact mul_lt_mul_of_pos_left (secant_beta (by norm_num : (0:ℝ) < 23/100)
    (by linarith only [ha] : 23/100 ≤ α-1) hd he hh) (rpow_pos_of_pos (hpos _) _)

theorem tri8_outer_exact (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hne : i ≠ j)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) (hgap : 18/5 ≤ v i - v k)
    (ha : triadOrder ≤ α) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) :=
  tri8_outer hp hn hi hj hk hne hij hjk hgap (by linarith only [ha,triad_interval.1])

end Selection
