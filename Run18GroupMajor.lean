import Run18MixGroup
import Run18BarrierProfile

/-! Simultaneous truncation of a priced group and arbitrary
remaining labels. The latter are charged individually. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p u : Fin n → ℝ} {r : Fin n → Fin n}

theorem group18_major (hp : Law p) (hr : Active p r)
    (hu : Law u) (a d : Fin n → ℝ) (t z : ℝ)
    (he : ∀ x : Fin n → ℝ, ∀ i, 0 < u i →
      x i + d i ≤ mix18X r a x - z ∨ d i = -t) :
    gaussianWidth u ≤ clip10U z + (n:ℝ)*clip10U t - ∑ i, u i*d i := by
  let F := fun (i : Fin n) (x : Fin n → ℝ) => max (x i-t) 0
  let Y := fun x => max (mix18X r a x-z) 0
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) (gaussianSpace n) :=
    (((canonical_scores n).1 i).sub (integrable_const _)).pos_part
  have hj : Integrable Y (gaussianSpace n) :=
    ((mix18_center r a).1.sub (integrable_const z)).pos_part
  have h₀ : ∀ x, 0 ≤ ∑ i, F i x :=
    fun _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h := mix18_major hu d (f := fun x => Y x + ∑ i, F i x)
    (hj.add (integrable_finset_sum _ hi)) (by
      intro x i hxi
      rcases he x i hxi with h|h
      · exact (h.trans (le_max_left _ _)).trans (le_add_of_nonneg_right (h₀ x))
      rw [h,←sub_eq_add_neg]
      exact ((le_max_left _ _).trans (Finset.single_le_sum (f := fun j => F j x)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ i))).trans
          (le_add_of_nonneg_left (le_max_right _ _)))
  rw [integral_add hj (integrable_finset_sum _ hi),integral_finset_sum _ hi] at h
  have hy := mix18_order hp hr a z
  rw [bin18_stop_value] at hy
  simp only [F,barrier18_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans (sub_le_sub_right (add_le_add hy le_rfl) _)

end Selection
