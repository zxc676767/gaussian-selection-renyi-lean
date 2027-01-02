import Run18LowBandMills
import Run18LowBandTilt

/-! Choosing the exponential parameter absorbs the entire price of
conditioning on a win against every label. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_budget {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hx : 0 ≤ x) (hu : 0 < u) (hu' : u^2 = 2*log r)
    (hp : gaussianPhi (-x/√2) ≤ r*b) :
    Integrable (fun t => lowband18Tilt x u (x/2+1+u) t / b) ∧
      (∫ t, lowband18Tilt x u (x/2+1+u) t / b) ≤ 1 := by
  obtain ⟨hi,he⟩ := lowband18_tilt_mass x u (x/2+1+u)
  refine ⟨hi.div_const b,?_⟩
  rw [integral_div,he,div_le_iff₀ hb,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (lowband18_shift hx hu) (exp_pos _).le)
  rw [mul_left_comm,← exp_add,
    show u^2/2-u*(x/2+1+u)+u*(x/2+1) = -log r by linarith only [hu'],
    exp_neg,exp_log hr,← div_eq_mul_inv,div_le_iff₀ hr,mul_comm b]
  exact hp

end Selection
