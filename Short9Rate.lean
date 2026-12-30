import Short9Axis

/-! A quantitative separation of the curvature thresholds at two prices.
Only the scores at the two endpoints occur in the interval hypothesis. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {a b : ℝ}

theorem short9_rate_deriv (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    let M := gaussianM p v
    HasDerivAt (fun t => deriv M t / M t ^ 2)
      ((M x * deriv (deriv M) x - 2*(deriv M x)^2) / (M x)^3) x := by
  intro M
  obtain ⟨h1,h2⟩ := gaussianM_smooth hp v
  have h0 : M x ≠ 0 := (gaussianM_pos hp v x).ne'
  change Differentiable ℝ M at h1
  change Differentiable ℝ (deriv M) at h2
  convert (h2 x).hasDerivAt.div ((h1 x).hasDerivAt.pow 2) (pow_ne_zero _ h0) using 1
  push_cast
  field_simp
  ring

theorem short9_rate_separation (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (ha : 0 ≤ a) (hab : a < b)
    (h : (15/4 ≤ gaussianM p v a ∧ 5/4 ≤ gaussianM p v b-b) ∨
      (3 ≤ gaussianM p v a ∧ 13/5 ≤ gaussianM p v b-b)) :
    let M := gaussianM p v
    deriv M b / (M b)^2 + (1/200)/(M b)^3 * (b-a) ≤ deriv M a / (M a)^2 := by
  intro M
  let f := fun t => deriv M t / (M t)^2
  let g := fun t => (M t * deriv (deriv M) t - 2*(deriv M t)^2) / (M t)^3
  have hd (t : ℝ) : HasDerivAt f (g t) t := short9_rate_deriv hp v t
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hm := gaussianM_increasing hp v hz.1
  have hy : M b-b < M z-z := gaussianM_difference hp v hz.2
  have hx := ha.trans hz.1.le
  have hu : M z * deriv (deriv M) z + 1/200 ≤ 2*(deriv M z)^2 := by
    rcases h with h|h
    · exact short9_short_gap hp hv ht hx (h.1.trans hm.le) (h.2.trans hy.le)
    exact short9_inner_gap hp hv ht hx (h.1.trans hm.le) (h.2.trans hy.le)
  have hp' : 0 < M z := gaussianM_pos hp v z
  have hq := pow_le_pow_left₀ hp'.le (gaussianM_increasing hp v hz.2).le 3
  have hq' := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1/200 by norm_num)
    (pow_pos hp' 3) hq
  have hg : g z ≤ -((1/200)/(M b)^3) := by
    unfold g
    apply le_trans _ (neg_le_neg hq')
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) (pow_pos hp' 3).le
  rw [he,div_le_iff₀ (sub_pos.mpr hab)] at hg
  unfold f at hg
  linarith only [hg]

theorem short9_rate_strict (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (ha : 0 ≤ a) (hab : a < b)
    (h : (15/4 ≤ gaussianM p v a ∧ 5/4 ≤ gaussianM p v b-b) ∨
      (3 ≤ gaussianM p v a ∧ 13/5 ≤ gaussianM p v b-b)) :
    deriv (gaussianM p v) b / (gaussianM p v b)^2 <
      deriv (gaussianM p v) a / (gaussianM p v a)^2 := by
  have hb := gaussianM_pos hp v b
  have he : 0 < (1/200)/(gaussianM p v b)^3 * (b-a) :=
    mul_pos (by positivity) (sub_pos.mpr hab)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ he) (short9_rate_separation hp hv ht ha hab h)

end Selection
