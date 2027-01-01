import Min12Power

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {a b c x y d r s t : ℝ} {m n : ℕ}

/-- A finite list of polynomial inequalities using only values. -/
def Min12Flag (a b c x y e f g : ℝ) (m n : ℕ) (r s t : ℝ) : Prop :=
  0 < m ∧ 0 < n ∧ 1 < r ∧ 0 < s ∧ 0 < t ∧
    r^n*b^m < a^m ∧ a^m < s^n*b^m ∧ c^m < t^n*b^m ∧
    y*(s-1)+x*(t-1) < 0 ∧ 0 < min12Polynomial a b c x y e f g r m n

/-- A strict certificate at one rational exponent tests every possible
stationary exponent, including irrational ones. -/
def Min12Rational (a b c x y e f g : ℝ) : Prop :=
  ∃ (m n : ℕ) (r s t : ℚ), Min12Flag a b c x y e f g m n r s t

theorem min12_flag_valid {e f g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (flag : Min12Flag a b c x y e f g m n r s t) :
    ∃ d > (0:ℝ), min12Score a b c x y d < 0 ∧
      0 < min12Lower a b c x y e f g (exp (d*log (a/b))) d := by
  obtain ⟨hm,hn,hr,hs,ht,h1,h2,h3,h4,h5⟩ := flag
  let d := (m:ℝ)/n
  have hd : 0 < d := by unfold d;positivity
  have hu := min12_power_exact ha hb hn (rfl : d = (m:ℝ)/n)
  have hv := min12_power_exact hc hb hn (rfl : d = (m:ℝ)/n)
  have h1' := min12_power_move hb (exp_pos _).le hn (h1.le.trans_eq hu.symm)
  have h2' := min12_power_move hb hs.le hn (hu.trans_le h2.le)
  have h3' := min12_power_move hb ht.le hn (hv.trans_le h3.le)
  refine ⟨d,hd,?_,?_⟩
  · rw [min12Score,min12Signal,← log_inv,inv_div]
    linarith only [h4,mul_le_mul_of_nonneg_left h2' hy.le,
      mul_le_mul_of_nonneg_left h3' hx.le]
  exact ((min12_polynomial_pos ha hb hc hr hn (rfl : d = (m:ℝ)/n)).mp h5).trans_le
    (min12_lower_mono ha hb hc hx hy he hf hg hd hr h1')

theorem min12_positive_edges (x y : ℝ) :
    0 < min12X x y ∧ 0 < min12Y x y ∧ 0 < min12Z x y := by
  unfold min12X min12Y min12Z tri8Weight
  exact ⟨mul_pos (exp_pos _) (div_pos (gaussianPhi_pos _) (by positivity)),
    mul_pos (exp_pos _) (div_pos (gaussianPhi_pos _) (by positivity)),
    mul_pos (exp_pos _) (div_pos (gaussianPhi_pos _) (by positivity))⟩

theorem min12_rational_valid
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : Min12Rational a b c x y (min12X x y) (min12Y x y) (min12Z x y)) :
    ∃ d > (0:ℝ), min12Score a b c x y d < 0 ∧ 0 < min12Surplus a b c x y d := by
  obtain ⟨m,n,r,s,t,flag⟩ := h
  obtain ⟨he,hf,hg⟩ := min12_positive_edges x y
  exact min12_flag_valid ha hb hc hx hy he hf hg flag

end Selection
