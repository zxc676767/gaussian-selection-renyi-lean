import Tri8Rank
import Tri8Scaled
import Tri8Outer

/-! The rank-dependent curvature certificate cuts the full
three-coordinate triangle down to diameter less than 16/5. -/
noncomputable section
open Real SharpGap
namespace Selection

theorem tri8_short_rate {d s : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 9/2)
    (hs : gaussianOddsRate d ≤ s) :
    tri8P (d/(16/5)) ≤ (16/5)*((23/100)*s) := by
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
  unfold tri8P
  linarith only [hh,sq_nonneg d]

theorem tri8_short_rise (x s : ℝ) : rise (x/(16/5)) ((16/5)*s) = (16/5)*rise x s := by
  have hx : x/(16/5) = 0 ↔ x = 0 := by constructor <;> intro h <;> linarith
  simp only [rise,hx,show x/(16/5)*(16/5*s)=x*s by ring]
  split <;> ring

theorem tri8_short_fall (x s : ℝ) : fall (x/(16/5)) ((16/5)*s) = (16/5)*fall x s := by
  have hx : x/(16/5) = 0 ↔ x = 0 := by constructor <;> intro h <;> linarith
  simp only [fall,hx,show x/(16/5)*(16/5*s)=x*s by ring]
  split <;> ring

theorem tri8_asym_scalar {d e s t : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hd' : d ≤ 9/2) (hg : 16/5 ≤ d+e)
    (hs : gaussianOddsRate d ≤ s) (ht : t ≤ s+103/400*d+e/3) :
    fall e ((23/100)*t) < rise d ((23/100)*s) := by
  have h := tri8_second_scaled (w := d/(16/5)) (y := e/(16/5)) (by positivity)
    (by linarith only [hd']) (by positivity) (by linarith only [hg])
    (tri8_short_rate hd hd' hs)
  have hl : (16/5)*(23/100*t) ≤ 16/5*(23/100*s)+607/1000*(d/(16/5))+393/500*(e/(16/5)) := by
    linarith only [ht,hd,he]
  have hu := (fall_mono (by positivity : 0 ≤ e/(16/5)) hl).trans_lt h
  rw [tri8_short_rise,tri8_short_fall] at hu
  linarith only [hu]

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {α : ℝ}

theorem tri8_asym_rate (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hj : 0 < p j) (hk : 0 < p k) (hne' : j ≠ k)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) :
    secRate (gaussianJ p v) (v j) (v k) ≤
      secRate (gaussianJ p v) (v i) (v j) + 103/400*(v i-v j)+(v j-v k)/3 := by
  have hs1 := (tri8_score_bound (v := v) hp hij (K := 103/400) (by
    intro t ht
    linarith only [tri8_rank_two hp hn hj hk hne' ht.1 (hjk.trans ht.1)])).1
  have hs2 := (tri8_score_bound (v := v) hp hjk (K := 1/3) (by
    intro t ht
    have hcap := (gaussianM_fisher hp (by omega) hk ht.1).2
    rw [hn] at hcap
    norm_num at hcap
    linarith only [hcap])).2
  linarith only [hs1,hs2]

theorem tri8_short_outer (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hne : i ≠ j) (hne' : j ≠ k)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) (hgap : 16/5 ≤ v i - v k)
    (ha : 123/100 ≤ α) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  rcases le_total (18/5) (v i-v k) with h|h
  · exact tri8_outer hp hn hi hj hk hne hij hjk h ha
  have hd := sub_nonneg.mpr hij
  have he := sub_nonneg.mpr hjk
  have hs := actual_rate_lower hp hi hj hne hij
  have hh := tri8_asym_scalar hd he (by linarith only [h,hjk]) (by linarith only [hgap]) hs
    (t := secRate (gaussianJ p v) (v j) (v k)) (tri8_asym_rate hp hn hj hk hne' hij hjk)
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  unfold scorePower
  rw [rise_divided hJ hpos hij (α-1),fall_divided hJ hpos hjk (α-1),sub_pos]
  exact mul_lt_mul_of_pos_left (secant_beta (by norm_num : (0:ℝ) < 23/100)
    (by linarith only [ha] : 23/100 ≤ α-1) hd he hh) (rpow_pos_of_pos (hpos _) _)

theorem tri8_short_outer_exact (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hne : i ≠ j) (hne' : j ≠ k)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) (hgap : 16/5 ≤ v i - v k)
    (ha : triadOrder ≤ α) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) :=
  tri8_short_outer hp hn hi hj hk hne hne' hij hjk hgap (by linarith only [ha,triad_interval.1])

end Selection

