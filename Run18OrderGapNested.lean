import Run18ExchangeRateLaw

/-! Equal entropy with more followers forces both endpoints of the mass interval to move outwards. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordgap18_nested (hk : 0 < k) (hl : k < l) (ha : 1 < a)
    (hp : Law p) (hq : Law q) (he : entropy a p = entropy a q)
    (H : TwoMass p 1 k c s) (K : TwoMass q 1 l d t) :
    t < s ∧ c < d := by
  have hh := (exchangerate18_law hk hl ha hp hq he H K).2
  refine ⟨?_,hh⟩
  have h1 := H.exchangerate18_total hp
  have h2 := K.exchangerate18_total hq
  have h3 := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl : (k:ℝ) < l) K.1
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  linarith only [hh,h1,h2,h3]

theorem ordgap18_power (H : TwoMass p 1 k c s) (hp : Law p) (hu : 0 < u) :
    ∑ i, (p i)^(1+u) = c*c^u + (1-c)*s^u := by
  rw [H.exchangerate18_power hp (lt_add_of_pos_right _ hu),
    Real.rpow_add H.px,Real.rpow_one,add_sub_cancel_left]

theorem ordgap18_weight (hk : 0 < k) (hp : Law p) (H : TwoMass p 1 k c s) :
    0 < 1-c := by
  rw [H.exchangerate18_total hp]
  exact mul_pos (Nat.cast_pos.mpr hk) H.1

end Selection
