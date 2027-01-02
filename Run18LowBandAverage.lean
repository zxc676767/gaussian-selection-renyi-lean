import Run18LowBandTilt

/-! An affine majorization certificate for the score, obtained by
integrating against the actual normalized winning density. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_average {y c : ℝ} {f : ℝ → ℝ} (hp : Law p)
    (hu : 0 < u) (hf : Integrable f) (hm : (∫ t, f t) ≤ 1)
    (hl : ∀ t, nearDensity p v y t * (1+u*(millsL t-c)) ≤ f t) :
    gaussianM p v y ≤ c := by
  obtain ⟨h1,e1⟩ := near_mass hp v y
  obtain ⟨h2,e2⟩ := near_first hp v y
  have hb : ∀ t, nearDensity p v y t + u*(nearDensity p v y t * millsL t -
      c * nearDensity p v y t) ≤ f t := by
    intro t
    linarith only [hl t]
  have h3 : Integrable (fun t => u*(nearDensity p v y t * millsL t -
      c * nearDensity p v y t)) := (h2.sub (h1.const_mul c)).const_mul u
  have ht := (integral_mono (h1.add h3) hf hb).trans hm
  simp only [Pi.add_apply] at ht
  rw [integral_add h1 h3,integral_mul_left,
    integral_sub h2 (h1.const_mul c),integral_mul_left,e1,e2,mul_one] at ht
  exact le_of_not_gt fun hs => (not_lt_of_ge ht)
    (lt_add_of_pos_right _ (mul_pos hu (sub_pos.mpr hs)))

end Selection
