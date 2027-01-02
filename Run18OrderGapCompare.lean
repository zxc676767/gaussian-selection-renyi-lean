import Run18OrderGapLine

/-! The inner two-point law has a strictly smaller convex expectation when the two barycenters agree. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordgap18_interpolate (φ : ℝ → ℝ) (hxy : x < y)
    (he : c*v+(1-c)*z = d*y+(1-d)*x) :
    c*ordgap18Line φ x y v + (1-c)*ordgap18Line φ x y z = d*φ y+(1-d)*φ x := by
  have hp := sub_pos.mpr hxy
  have h1 : c*((y-v)/(y-x))+(1-c)*((y-z)/(y-x)) = 1-d := by
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff hp.ne']
    linarith only [he]
  have h2 : c*((v-x)/(y-x))+(1-c)*((z-x)/(y-x)) = d := by
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff hp.ne']
    linarith only [he]
  unfold ordgap18Line
  linear_combination φ x * h1 + φ y * h2

theorem ordgap18_compare {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ (Ici 0) φ)
    (hc : 0 < c) (hc' : 0 < 1-c) (hx : 0 ≤ x)
    (hz : x < z) (hv : z < v) (hy : v < y)
    (he : c*v+(1-c)*z = d*y+(1-d)*x) :
    c*φ v + (1-c)*φ z < d*φ y + (1-d)*φ x := by
  rw [← ordgap18_interpolate φ (hz.trans (hv.trans hy)) he]
  exact add_lt_add
    (mul_lt_mul_of_pos_left (ordgap18_chord hφ hx (hz.trans hv) hy) hc)
    (mul_lt_mul_of_pos_left (ordgap18_chord hφ hx hz (hv.trans hy)) hc')

end Selection
