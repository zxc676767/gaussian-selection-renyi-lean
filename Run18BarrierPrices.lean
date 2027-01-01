import Run18MixMajor

/-! Independent prices give a separable upper bound even when many
coordinates are zero. -/
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ}

theorem barrier18_one (i : Fin n) (t : ℝ) :
    (∫ x, max (x i-t) 0 ∂gaussianSpace n) = clip10U t := by
  have hm : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
  have hf : Measurable (fun x : ℝ => max (x-t) 0) := by fun_prop
  rw [←integral_map hm.aemeasurable hf.aestronglyMeasurable,canonical_map,bin18_stop_value]

theorem barrier18_prices [NeZero n] (hp : Law p) (a : Fin n → ℝ) :
    gaussianWidth p ≤ (∑ i, clip10U (a i)) + ∑ i, p i*a i := by
  let F := fun (i : Fin n) (x : Fin n → ℝ) => max (x i-a i) 0
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) (gaussianSpace n) :=
    (((canonical_scores n).1 i).sub (integrable_const _)).pos_part
  have h := mix18_major hp (-a) (integrable_finset_sum _ hi) (by
    intro x i _
    rw [Pi.neg_apply,←sub_eq_add_neg]
    exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => F j x)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)))
  rw [integral_finset_sum _ hi] at h
  simpa only [F,barrier18_one,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add] using h

theorem barrier18_cost (hp : Law p) (i : Fin n) (t z : ℝ) :
    (∑ j, p j * (if j = i then -z else t)) = t - p i*(z+t) := by
  have he (j : Fin n) : p j * (if j = i then -z else t) =
      p j*t - if j = i then p i*(z+t) else 0 := by
    by_cases h : j = i
    · subst j;simp;ring
    simp [h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hp.2]
  simp

theorem barrier18_charges (i : Fin n) (t z : ℝ) :
    (∑ j : Fin n, clip10U (if j = i then -z else t)) =
      clip10U (-z) + (↑(n-1 : ℕ) : ℝ)*clip10U t := by
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),if_pos rfl]
  have he : (∑ j ∈ Finset.univ.erase i, clip10U (if j = i then -z else t)) =
      ∑ _j ∈ Finset.univ.erase i, clip10U t := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin]

end Selection
