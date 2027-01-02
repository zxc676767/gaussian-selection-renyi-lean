import Run18ExchangeRateRate

/-! Necessary condition obtained by eliminating both total tail masses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem exchangerate18_barrier {x C : ℝ} (hx : 0 < x) (hr : u < r)
    (hl : r*z ≤ C*(r-u)) (hu : r ≤ (1+2*z/x^2)*u) :
    x^2+2*z ≤ 2*C := by
  have hw : x^2*(r-u) ≤ 2*z*u := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',
      le_div_iff₀ (sq_pos_of_pos hx)] at hu
    linarith only [hu]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr)
  linarith only [hl,hw]

end Selection
