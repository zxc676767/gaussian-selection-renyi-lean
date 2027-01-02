import Run18OrderGapNested
import Run18OrderGapCompare

/-! Weight the order-u powers by the probabilities themselves. Equal entropy makes these two-point means equal. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordgap18_lift {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ (Ici 0) φ)
    (hk : 0 < k) (hl : k < l) (hu : 0 < u) (hp : Law p) (hq : Law q)
    (he : entropy (1+u) p = entropy (1+u) q)
    (H : TwoMass p 1 k c s) (K : TwoMass q 1 l d t) :
    c*φ (c^u)+(1-c)*φ (s^u) < d*φ (d^u)+(1-d)*φ (t^u) := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨hs,hd⟩ := ordgap18_nested hk hl ha hp hq he H K
  have hm := ((entropy_fiber_eq_power hp ha _).mp he).trans
    ((entropy_fiber_eq_power hq ha _).mp rfl).symm
  rw [ordgap18_power H hp hu,ordgap18_power K hq hu] at hm
  exact ordgap18_compare hφ H.px (ordgap18_weight hk hp H) (Real.rpow_nonneg K.1.le _)
    (Real.rpow_lt_rpow K.1.le hs hu) (Real.rpow_lt_rpow H.1.le H.2.1 hu)
    (Real.rpow_lt_rpow H.px.le hd hu) hm

theorem ordgap18_compose (hx : 0 < x) (hu : 0 < u) (v : ℝ) :
    (x^u)^(v/u) = x^v := by rw [← Real.rpow_mul hx.le,mul_div_cancel₀ _ hu.ne']

end Selection
