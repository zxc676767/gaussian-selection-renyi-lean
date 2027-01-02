import Run18OrderGapLift
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Strict inequalities for power sums on the two sides of the equality order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordgap18_high (hk : 0 < k) (hl : k < l) (hu : 0 < u) (hv : u < v)
    (hp : Law p) (hq : Law q) (he : entropy (1+u) p = entropy (1+u) q)
    (H : TwoMass p 1 k c s) (K : TwoMass q 1 l d t) :
    (∑ i, (p i)^(1+v)) < ∑ i, (q i)^(1+v) := by
  have hh := ordgap18_lift (strictConvexOn_rpow ((one_lt_div hu).mpr hv))
    hk hl hu hp hq he H K
  rw [ordgap18_power H hp (hu.trans hv),ordgap18_power K hq (hu.trans hv)]
  simpa only [ordgap18_compose H.px hu,ordgap18_compose K.px hu,
    ordgap18_compose H.1 hu,ordgap18_compose K.1 hu] using hh

theorem ordgap18_low (hk : 0 < k) (hl : k < l) (hv : 0 < v) (hu : v < u)
    (hp : Law p) (hq : Law q) (he : entropy (1+u) p = entropy (1+u) q)
    (H : TwoMass p 1 k c s) (K : TwoMass q 1 l d t) :
    (∑ i, (q i)^(1+v)) < ∑ i, (p i)^(1+v) := by
  have hx := hv.trans hu
  have hh := ordgap18_lift
    (strictConcaveOn_rpow (div_pos hv hx) ((div_lt_one hx).mpr hu)).neg hk hl hx hp hq he H K
  rw [ordgap18_power H hp hv,ordgap18_power K hq hv]
  simp only [Pi.neg_apply,ordgap18_compose H.px hx,ordgap18_compose K.px hx,
    ordgap18_compose H.1 hx,ordgap18_compose K.1 hx,mul_neg] at hh
  linarith only [hh]

end Selection
