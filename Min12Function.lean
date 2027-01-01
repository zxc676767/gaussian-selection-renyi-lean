import Min12Kernel
import Min12Restriction

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- A pair of these terms interpolates the second variation in the order. -/
def min12Piece (c u z t : ℝ) := c*exp (t*z) - u*min12J (t*z)
def min12PieceD (c u z t : ℝ) := (c*exp (t*z) - u*min12J1 (t*z))*z
def min12PieceDD (c u z t : ℝ) := (c*exp (t*z) - u*min12J2 (t*z))*z^2

def min12Under (c u z t : ℝ) :=
  (c*exp (z/4)*(1+z*(t-1/4)) - max u 0 * (exp (t*z)/4+1/12))*z^2

/-- Any U, V satisfying xU + yV = N are admissible. -/
def min12F (A B C U V p q t : ℝ) :=
  min12Piece A (U*p) p t + min12Piece B (V*q) (-q) t + C

def min12L (A B U V p q t : ℝ) :=
  min12Under A (U*p) p t + min12Under B (V*q) (-q) t

variable {c u z t : ℝ}

theorem min12_piece_deriv (hz : z ≠ 0) (ht : 0 < t) (c u : ℝ) :
    HasDerivAt (min12Piece c u z) (min12PieceD c u z t) t := by
  have hd := (hasDerivAt_id' t).mul_const z
  convert (hd.exp.const_mul c).sub
    (((min12_J_deriv (mul_ne_zero ht.ne' hz)).comp t hd).const_mul u) using 1
  unfold min12PieceD
  ring

theorem min12_piece_second (hz : z ≠ 0) (ht : 0 < t) (c u : ℝ) :
    HasDerivAt (min12PieceD c u z) (min12PieceDD c u z t) t := by
  have hd := (hasDerivAt_id' t).mul_const z
  convert ((hd.exp.const_mul c).sub
    (((min12_J1_deriv (mul_ne_zero ht.ne' hz)).comp t hd).const_mul u)).mul_const z using 1
  unfold min12PieceDD
  ring

theorem min12_piece_lower (hc : 0 ≤ c) (u : ℝ) (hz : z ≠ 0) (ht : 0 < t) :
    min12Under c u z t ≤ min12PieceDD c u z t := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub
  · rw [mul_assoc c]
    apply mul_le_mul_of_nonneg_left _ hc
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (z*(t-1/4))) (exp_pos (z/4)).le
    rwa [add_comm (z*(t-1/4)),← exp_add,show z/4+z*(t-1/4)=t*z by ring] at hh
  have hh := min12_J2_interval (mul_ne_zero ht.ne' hz)
  exact mul_le_mul (le_max_left _ _) hh.2 hh.1 (le_max_right _ _)

theorem min12_under_concave (c u z : ℝ) : ConcaveOn ℝ univ (min12Under c u z) := by
  refine ⟨convex_univ,?_⟩
  intro r _ s _ a b ha hb hab
  have hh := convexOn_exp.2 (mem_univ (r*z)) (mem_univ (s*z)) ha hb hab
  simp only [smul_eq_mul,show a*(r*z)+b*(s*z) = (a*r+b*s)*z by ring] at hh
  simp only [smul_eq_mul,min12Under]
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (le_max_right u 0) (sq_nonneg z))
  linarith only [hh',congrArg (·*((c*exp (z/4)*(1-z/4)-max u 0/12)*z^2)) hab]

end Selection
