import OddsDefs

/-! The derivative test for the binary logarithmic gap. -/
noncomputable section
open Filter Real
open scoped Topology
namespace BinaryTest

/-- The derivative is the difference of the two normalized slopes. -/
theorem gap_derivative {A : ℝ → ℝ} (h : regular A) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (gap A p)
      (exp s * deriv A (exp s) / A (exp s) - exp (p*s) / (1 + exp (p*s))) s := by
  obtain ⟨hd, hpos, hlt⟩ := h (exp s) (exp_pos s)
  have hl : HasDerivAt (fun x => log (A (exp x)))
      (exp s * deriv A (exp s) / A (exp s)) s := by
    rw [mul_comm (exp s)]
    exact (hd.hasDerivAt.comp s (hasDerivAt_exp s)).log (hpos.trans hlt).ne'
  have hr : HasDerivAt (fun x => log (1 + exp (p*x)) / p)
      (exp (p*s) / (1 + exp (p*s))) s := by
    have hne : 1 + exp (p*s) ≠ 0 := (add_pos one_pos (exp_pos _)).ne'
    have he := (((((hasDerivAt_id' s).const_mul p).exp).const_add 1).log hne).div_const p
    rw [mul_one, div_right_comm, mul_div_cancel_right₀ _ hp.ne'] at he
    exact he
  exact hl.sub hr

theorem gap_sign {A : ℝ → ℝ} (h : regular A) {p : ℝ} (hp : 0 < p) (s : ℝ) (hs : 0 < s) :
    DifferentiableAt ℝ (gap A p) s ∧
    (deriv (gap A p) s < 0 ↔ odds A s / s < p) ∧
    (0 < deriv (gap A p) s ↔ p < odds A s / s) := by
  obtain ⟨_, hpos, hlt⟩ := h (exp s) (exp_pos s)
  have hA := hpos.trans hlt
  have hd := sub_pos.mpr hlt
  have hr := div_pos hpos hd
  have he := add_pos one_pos (exp_pos (p*s))
  have hg := gap_derivative h hp s
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.deriv, odds, div_lt_iff₀ hs, lt_div_iff₀ hs, log_lt_iff_lt_exp hr,
    lt_log_iff_exp_lt hr, sub_neg, sub_pos, div_lt_div_iff₀ hA he, div_lt_div_iff₀ he hA,
    div_lt_iff₀ hd, lt_div_iff₀ hd]
  constructor <;> constructor <;> intro hineq <;> linarith only [hineq]

/-- Differentiating reciprocal symmetry at one gives A'(1) = A(1)/2. -/
theorem odds_zero {A : ℝ → ℝ} (h : regular A)
    (hsym : ∀ t : ℝ, 0 < t → A t = t * A t⁻¹) : odds A 0 = 0 := by
  obtain ⟨hd, hpos, _⟩ := h 1 one_pos
  have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-1) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).inv one_ne_zero
  have hd' : HasDerivAt A (deriv A 1) ((1 : ℝ)⁻¹) := by
    rw [inv_one]
    exact hd.hasDerivAt
  have ha : HasDerivAt A (A 1 - deriv A 1) 1 := by
    have he := (hasDerivAt_id' (1 : ℝ)).mul (hd'.comp 1 hi)
    simp only [Function.comp_def, inv_one, one_mul, mul_neg_one, ← sub_eq_add_neg] at he
    apply he.congr_of_eventuallyEq
    exact (eventually_gt_nhds one_pos).mono fun t ht => hsym t ht
  have heq := hd.hasDerivAt.unique ha
  rw [one_mul] at hpos
  rw [odds, exp_zero, one_mul, ← heq, div_self hpos.ne', log_one]

end BinaryTest
