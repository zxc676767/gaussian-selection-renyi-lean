import Run18OrderQuadInner

/-! The quadrature on the rectangle is an ordinary iterated pair of integrals in the two real variables. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ}
open scoped Classical

theorem orderquad18_fubini (hf : ContinuousOn F (orderquad18D x y a c)) (t : ℝ) :
    orderquad18I F x y a c t =
      ∫ u in Icc x y, ∫ b in Icc a c, if F (u,b) < t then (1:ℝ) else 0 := by
  let f := (orderquad18L F x y a c t).indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume :=
    (integrable_indicator_iff (orderquad18_meas hf t)).mpr
      (integrableOn_const.mpr (Or.inr (orderquad18_finite F x y a c t)))
  calc
    orderquad18I F x y a c t = ∫ u, ∫ b, f (u,b) := integral_prod f hi
    _ = ∫ u in Icc x y, ∫ b, f (u,b) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      apply integral_eq_zero_of_ae
      filter_upwards with b
      exact indicator_of_not_mem (show (u,b) ∉ orderquad18L F x y a c t from
        fun h => hu h.1.1) _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have he : (∫ b in Icc a c, f (u,b)) = ∫ b, f (u,b) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro b hb
        exact indicator_of_not_mem (show (u,b) ∉ orderquad18L F x y a c t from
          fun h => hb h.1.2) _
      refine he.symm.trans ?_
      apply setIntegral_congr_fun measurableSet_Icc
      intro b hb
      simp only [f,indicator,orderquad18L,mem_setOf_eq,
        show (u,b) ∈ orderquad18D x y a c from ⟨hu,hb⟩,true_and]

end Selection
