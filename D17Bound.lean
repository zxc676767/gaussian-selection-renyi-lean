import D17Power
import D17Charge

noncomputable section
namespace Selection

def d17Order (d : Bool) : ℝ := if d then 1/8 else 1/4

theorem d17_u_bound (d : Bool) {a b : ℂ}
    (hs : Gauss15Safe a b) (hp : ‖gauss15P a b‖ ≤ 2.8) :
    ‖gauss15U (d17Order d) a b‖ ≤ 1.3 := by
  obtain ⟨m,hm,ht⟩ : ∃ m : ℕ, 4 ≤ m ∧ (m:ℝ)*d17Order d = 1 := by
    cases d
    · exact ⟨4,le_rfl,by norm_num [d17Order]⟩
    exact ⟨8,by decide,by norm_num [d17Order]⟩
  have he := gauss15_root ht hs
  by_contra! hh
  have h : (1.3:ℝ)^4 ≤ ‖gauss15P a b‖ := by
    rw [←he,norm_pow]
    exact (pow_le_pow_left₀ (by norm_num) hh.le 4).trans
      (pow_le_pow_right₀ (by linarith only [hh]) hm)
  linarith only [h,hp]

theorem d17_estimates (d : Bool) {a b : ℂ} (hz : Gauss15Zone a b) :
    ‖gauss15U (d17Order d) a b‖ ≤ 1.3 ∧ ‖d17Opp a b‖ ≤ 25 ∧
      ‖d17V (d17Order d) a b‖ ≤ 215 := by
  have hs := gauss15_safe mid15_nonzero hz
  refine ⟨d17_u_bound d hs (gauss15_upper hz),d17_opp_bound hz,?_⟩
  have hP : 0 < ‖gauss15P a b‖ := lt_trans (div_pos (gauss15_scale_pos a b)
    (by norm_num)) (mid15_lower a b hz)
  have hp : 0 < tri8Prob a.re b.re := by
    rw [←tri8_mass_eval]
    exact tri8_mass_pos _ _
  have hc : Real.exp (gauss15Charge a b)*tri8Prob a.re b.re ≤ 12*‖gauss15P a b‖ := by
    change gauss15Scale a b ≤ _
    linarith only [mid15_lower a b hz]
  have ht : 0 ≤ d17Order d := by cases d <;> norm_num [d17Order]
  have hv : ‖gauss15P a b‖*‖d17V (d17Order d) a b‖ =
      d17Order d*‖d17K a b‖*‖gauss15U (d17Order d) a b‖ := by
    rw [←norm_mul,d17_v_mul _ hs,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht]
  have hu (m : ℕ) (h : (m:ℝ)*d17Order d = 1) :
      ‖gauss15U (d17Order d) a b‖^m = ‖gauss15P a b‖ := by rw [←norm_pow,gauss15_root h hs]
  cases d
  · exact d17_power4 (Real.exp_pos _).le (d17_energy hz) hp hP hc (d17_g_nonneg _ _)
      (d17_cauchy _ _) (d17_ratio hz.1 hz.2.1) (norm_nonneg _) (d17_k_bound a b) hv
      (hu 4 (by norm_num [d17Order]))
  exact d17_power8 (Real.exp_pos _).le (d17_energy hz) hp hP hc (d17_g_nonneg _ _)
    (d17_cauchy _ _) (d17_ratio hz.1 hz.2.1) (norm_nonneg _) (d17_k_bound a b) hv
    (hu 8 (by norm_num [d17Order]))

theorem d17_bounded (d : Bool) {p : Space15} (hp : p ∈ tube15) :
    (d17Pack (d17Order d) p).bounded := by
  obtain ⟨ha,hb,hc⟩ := gauss15_zones hp
  exact gauss15_three_estimates (d17_estimates d ha) (d17_estimates d hb)
    (d17_estimates d hc)

end Selection