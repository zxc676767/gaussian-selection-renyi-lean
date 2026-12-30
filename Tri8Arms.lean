import Tri8Sharp
import Tri8Tips
import Tri8Inside

/-! A single obstruction rectangle intersected with the short
triangle. Zero widths are included and handled as derivatives. -/
noncomputable section
open Real SharpGap
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {α d e s t : ℝ}

theorem tri8_strip (hd : 0 ≤ d) (he : 0 ≤ e) (hd' : d ≤ 16/5)
    (hs : gaussianOddsRate d ≤ s) (ht : t ≤ s+103/400*d+e/3)
    (hside : 2.8 ≤ d ∨ 2.91 ≤ e) :
    fall e ((23/100)*t) < rise d ((23/100)*s) := by
  apply lt_of_le_of_lt (fall_mono he (show 23/100*t ≤ 23/100*s+0.059225*d+23/300*e by
    linarith only [ht]))
  have h := tri8_odds_coarse hd (by linarith only [hd']) hs
  rcases hside with h1|h2
  · apply tri8_long_left h1 hd' he
    linarith only [h,pow_le_pow_left₀ (by norm_num) h1 2]
  exact tri8_long_right hd h2 (by linarith only [h,sq_nonneg d])

theorem tri8_sides (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hne : i ≠ j) (hne' : j ≠ k)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) (ha : 123/100 ≤ α)
    (hside : 16/5 ≤ v i-v k ∨ 2.8 ≤ v i-v j ∨ 2.91 ≤ v j-v k) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  rcases le_total (16/5) (v i-v k) with h|h
  · exact tri8_short_outer hp hn hi hj hk hne hne' hij hjk h ha
  rcases hside with h1|h1
  · exact tri8_short_outer hp hn hi hj hk hne hne' hij hjk h1 ha
  have hd := sub_nonneg.mpr hij
  have he := sub_nonneg.mpr hjk
  have hf := tri8_strip hd he (by linarith only [h,hjk]) (actual_rate_lower hp hi hj hne hij)
    (tri8_asym_rate hp hn hj hk hne' hij hjk) h1
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  unfold scorePower
  rw [rise_divided hJ hpos hij (α-1),fall_divided hJ hpos hjk (α-1),sub_pos]
  exact mul_lt_mul_of_pos_left (secant_beta (by norm_num : (0:ℝ) < 23/100)
    (by linarith only [ha] : 23/100 ≤ α-1) hd he hf) (rpow_pos_of_pos (hpos _) _)

theorem tri8_obstruction (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hne : i ≠ j) (hne' : j ≠ k)
    (hij : v j ≤ v i) (hjk : v k ≤ v j) (hac : v k < v i) (ha : triadOrder ≤ α)
    (hbad : divided (scorePower p v α) (v i) (v j) ≤ divided (scorePower p v α) (v j) (v k)) :
    α < 24/17 ∧ α-triadOrder < 2*(v i-v k) ∧ v i-v k < 16/5 ∧
      v i-v j < 2.8 ∧ v j-v k < 2.91 ∧
      divided (scorePower p v triadOrder) (v i) (v j) ≤
      divided (scorePower p v triadOrder) (v j) (v k) := by
  have h1 : α < 24/17 := by
    by_contra! h
    exact not_lt.mpr hbad (sub_pos.mp (tri8_high hp hi h hij hjk hac))
  have h2 : α-triadOrder < 2*(v i-v k) := by
    by_contra! h
    exact not_lt.mpr hbad (sub_pos.mp (tri8_inner hp hn hi hj hk hne hne' hij hjk hac h))
  have h3 : ¬(16/5 ≤ v i-v k ∨ 2.8 ≤ v i-v j ∨ 2.91 ≤ v j-v k) := by
    intro h
    exact not_lt.mpr hbad (sub_pos.mp (tri8_sides hp hn hi hj hk hne hne' hij hjk
      (by linarith only [ha,triad_interval.1]) h))
  push_neg at h3
  refine ⟨h1,h2,h3.1,h3.2.1,h3.2.2,?_⟩
  by_contra! h
  exact not_lt.mpr hbad (sub_pos.mp (scorePower_secant_transfer hp v hij hjk
    (by linarith only [triad_interval.1] : 1 < triadOrder) ha (sub_pos.mpr h)))

end Selection
