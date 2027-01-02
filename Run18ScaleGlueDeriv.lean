import Run18ScaleGlueBase

/-! One-sided derivative convergence yields the global derivative of the constant extension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

theorem scaleglue18_below (hd : ∀ t < 1, HasDerivAt p (q t) t) (L : ℝ) (ht : t < 1) :
    HasDerivAt (scaleglue18F p L) (q t) t :=
  (hd t ht).congr_of_eventuallyEq (scaleglue18_left p L ht)

theorem scaleglue18_join (hp : Tendsto p (𝓝[<] (1:ℝ)) (𝓝 L))
    (hd : ∀ t < 1, HasDerivAt p (q t) t) (hq : Tendsto q (𝓝[<] (1:ℝ)) (𝓝 0)) :
    HasDerivAt (scaleglue18F p L) 0 1 := by
  have hl : HasDerivWithinAt (scaleglue18F p L) 0 (Iic 1) 1 := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Iio 1)
      (fun t ht => (scaleglue18_below hd L ht).differentiableAt.differentiableWithinAt)
      (scaleglue18_cont hp).continuousWithinAt self_mem_nhdsWithin
    apply hq.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (scaleglue18_below hd L ht).deriv.symm
  have hr : HasDerivWithinAt (scaleglue18F p L) 0 (Ici 1) 1 := by
    apply (hasDerivAt_const (1:ℝ) L).hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
    intro t ht
    exact if_neg (not_lt_of_ge ht)
  have h := hl.union hr
  rwa [Iic_union_Ici,hasDerivWithinAt_univ] at h

theorem scaleglue18_deriv (hp : Tendsto p (𝓝[<] (1:ℝ)) (𝓝 L))
    (hd : ∀ t < 1, HasDerivAt p (q t) t) (hq : Tendsto q (𝓝[<] (1:ℝ)) (𝓝 0))
    (t : ℝ) : HasDerivAt (scaleglue18F p L) (scaleglue18F q 0 t) t := by
  rcases lt_trichotomy t 1 with h|rfl|h
  · rw [show scaleglue18F q 0 t = q t from if_pos h]
    exact scaleglue18_below hd L h
  · rw [show scaleglue18F q 0 1 = 0 from if_neg (lt_irrefl _)]
    exact scaleglue18_join hp hd hq
  rw [show scaleglue18F q 0 t = 0 from if_neg (not_lt_of_ge h.le)]
  exact (hasDerivAt_const t L).congr_of_eventuallyEq (scaleglue18_right p L h)

end Selection
