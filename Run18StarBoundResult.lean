import Run18StarBoundDefect
import MinPricing

/-! A two-sided error bound for every law. The lower estimate holds
at every minimizing price on the active face. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

variable [NeZero n] {r : Fin n → Fin n} {c : Fin n → ℝ}

theorem star18_bound (hp : Law p) (hj : 0 < p j) (hr : Active p r)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u) :
    star18Cost p j - gaussianWidth p ∈
      Icc 0 (∫ x, star18Loss p j c x ∂gaussianSpace n) := by
  refine ⟨sub_nonneg.mpr (star18_upper hp hj),?_⟩
  have hw : mix18Mean r c - ∑ i, p i * c i ≤ gaussianWidth p := by
    rw [gaussianWidth,width_eq_faceInf (canonical_scores n).1 hp hr]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨u,rfl⟩
    exact hc u
  have ha : Integrable (fun x => mix18Top r c x + star18Loss p j c x)
      (gaussianSpace n) := (mix18_top_int r c).add (star18_loss_int p j c)
  have hv := integral_mono (star18_envelope_int p j c) ha (star18_defect hj hr c)
  rw [integral_add (mix18_top_int r c) (star18_loss_int p j c)] at hv
  unfold mix18Mean at hw
  linarith only [hw,hv,star18_minor hp hj c]

theorem star18_sandwich (hp : Law p) (hj : 0 < p j) :
    ∃ c : Fin n → ℝ,
      pickMass (gaussianSpace n) (rule p (fun i x => x i) c) = p ∧
      star18Cost p j - gaussianWidth p ∈
        Icc 0 (∫ x, star18Loss p j c x ∂gaussianSpace n) := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨d,hd⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hp hr
  exact ⟨d,gaussian_face_mass hr hd,star18_bound hp hj hr hd⟩

end Selection
