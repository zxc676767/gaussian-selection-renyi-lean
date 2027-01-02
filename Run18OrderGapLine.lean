import Run18ExchangeRateLaw

/-! Interpolate a strictly convex observable at two interior points while keeping the endpoint barycenter fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

def ordgap18Line (φ : ℝ → ℝ) (x y z : ℝ) :=
  ((y-z)/(y-x))*φ x + ((z-x)/(y-x))*φ y

theorem ordgap18_chord {φ : ℝ → ℝ} (hc : StrictConvexOn ℝ (Ici 0) φ)
    (hx : 0 ≤ x) (hz : x < z) (hy : z < y) :
    φ z < ordgap18Line φ x y z := by
  have hp := sub_pos.mpr (hz.trans hy)
  have hh : (y-z)/(y-x)+(z-x)/(y-x) = 1 := by
    rw [← add_div,div_eq_iff hp.ne']
    ring
  have he : (y-z)/(y-x)*x+(z-x)/(y-x)*y = z := by
    field_simp [hp.ne']
    ring
  have ht := hc.2 (show x ∈ Ici (0:ℝ) from hx)
    (show y ∈ Ici (0:ℝ) from hx.trans (hz.trans hy).le)
    (hz.trans hy).ne (div_pos (sub_pos.mpr hy) hp) (div_pos (sub_pos.mpr hz) hp) hh
  simp only [smul_eq_mul,he] at ht
  exact ht

end Selection
