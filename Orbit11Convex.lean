import PowerProfile

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {α x y b : ℝ}

theorem orbit11_mvt (ha : 1 < α) (h : x < y) :
    ∃ c ∈ Ioo x y, y^α - x^α = α * c ^ (α-1) * (y-x) := by
  have h' (t : ℝ) := Real.hasDerivAt_rpow_const (x := t) (p := α) (Or.inr ha.le)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ α) (fun t => α * t ^ (α-1)) h
    ((continuous_iff_continuousAt.mpr fun t => (h' t).continuousAt).continuousOn)
    (fun t _ => h' t)
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

theorem orbit11_above (ha : 1 < α) (hb : 0 ≤ b) (hbx : b ≤ x) (h : x < y) :
    α * b ^ (α-1) * (y-x) < y^α - x^α := by
  obtain ⟨c,hc,he⟩ := orbit11_mvt ha h
  rw [he]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hb (hbx.trans_lt hc.1) (sub_pos.mpr ha)) (zero_lt_one.trans ha))
    (sub_pos.mpr h)

theorem orbit11_below (ha : 1 < α) (hy : 0 ≤ y) (hxb : x ≤ b) (h : y < x) :
    α * b ^ (α-1) * (y-x) < y^α - x^α := by
  obtain ⟨c,hc,he⟩ := orbit11_mvt ha h
  have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (hy.trans hc.1.le) (hc.2.trans_le hxb) (sub_pos.mpr ha))
    (zero_lt_one.trans ha)) (sub_pos.mpr h)
  linarith only [he,hh]

theorem orbit11_tangent (ha : 1 < α) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    α * b ^ (α-1) * (y-b) ≤ y^α - b^α := by
  rcases lt_trichotomy b y with h|h|h
  · exact (orbit11_above ha hb le_rfl h).le
  · simp [h]
  exact (orbit11_below ha hy le_rfl h).le

theorem orbit11_exchange (ha : 1 < α) {a c A B C k l m : ℝ}
    (hk : 0 < k) (hl : 0 ≤ l) (hm : 0 < m)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : b ≤ a) (hy : c ≤ b) (hu : a < A) (hv : C < c)
    (h₁ : k*a+l*b+m*c = 1) (h₂ : k*A+l*B+m*C = 1) :
    k*a^α + l*b^α + m*c^α < k*A^α + l*B^α + m*C^α := by
  have h₃ := congrArg (fun t => α * b ^ (α-1)*t) (h₂.trans h₁.symm)
  dsimp only at h₃
  linarith only [mul_lt_mul_of_pos_left (orbit11_above ha hb hx hu) hk,
    mul_le_mul_of_nonneg_left (orbit11_tangent ha hb hB) hl,
    mul_lt_mul_of_pos_left (orbit11_below ha hC hy hv) hm,h₃]

end Selection
