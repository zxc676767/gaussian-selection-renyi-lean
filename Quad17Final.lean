import Quad17Global
import Quad17Exact
import D17Trace

noncomputable section
namespace Selection

/-- Fixed 28 by 64 rule with rational nodes and weights. The sampled
density, Mills score and distribution functions still have real values. -/
def quad17Approx := quad17Grid quad17X quad17W

theorem quad17_approx (a b : ℝ) : |d17g a b - quad17Approx a b| ≤ 1/10^30 :=
  quad17_global quad17_exact a b

theorem quad17_profile (x y : ℝ) :
    |deriv (triad11Integral x y) 0 - quad17Approx x (x+y)| ≤ 1/10^30 ∧
    |deriv (triad11Integral x y) (-x) - quad17Approx (-x) y| ≤ 1/10^30 ∧
    |deriv (triad11Integral x y) (-(x+y)) - quad17Approx (-(x+y)) (-y)| ≤ 1/10^30 := by
  obtain ⟨h1,h2,h3⟩ := d17_profile x y
  rw [h1,h2,h3]
  exact ⟨quad17_approx _ _,quad17_approx _ _,quad17_approx _ _⟩

end Selection
