import NearMoments
import TriadScore
import ShortBound

/-! Three-label moment comparison with the diagonal. The same
ordered products bound the zeroth, first and second score moments. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {A B C : ℝ}

theorem tri8_kernel (hn : (positiveSupport p).card = 3)
    (h : ∀ i, 0 < p i → C ≤ v i ∧ v i ≤ A) (t B : ℝ) :
    gaussianK triadLaw 0 (t+(B-A)) ≤ gaussianK p v (t+B) ∧
    gaussianK p v (t+B) ≤ gaussianK triadLaw 0 (t+(B-C)) := by
  have hu : positiveSupport triadLaw = Finset.univ := by
    ext j
    rw [mem_positiveSupport]
    norm_num [triadLaw]
  have he (z : ℝ) : gaussianK triadLaw 0 z = ∏ _i ∈ positiveSupport p, gaussianPhi z := by
    simp [gaussianK,hu,hn]
  rw [he,he]
  unfold gaussianK
  constructor
  · refine Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le) ?_
    intro i hi
    apply gaussianPhi_mono
    linarith only [(h i (mem_positiveSupport.mp hi)).2]
  refine Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le) ?_
  intro i hi
  apply gaussianPhi_mono
  linarith only [(h i (mem_positiveSupport.mp hi)).1]

theorem tri8_order_integral {K G f : ℝ → ℝ} {x y : ℝ}
    (hi : Integrable (fun t => K t * f (t-x)))
    (hj : Integrable (fun t => G t * f (t-y)))
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, K (t+x) ≤ G (t+y)) :
    (∫ t, K t * f (t-x)) ≤ ∫ t, G t * f (t-y) := by
  rw [← integral_add_right_eq_self (fun t => K t * f (t-x)) x,
      ← integral_add_right_eq_self (fun t => G t * f (t-y)) y]
  refine integral_mono (hi.comp_add_right x) (hj.comp_add_right y) ?_
  intro t
  change K (t+x)*f (t+x-x) ≤ G (t+y)*f (t+y-y)
  rw [add_sub_cancel_right,add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (hg t) (hf t)

theorem tri8_compare (hp : Law p) (hn : (positiveSupport p).card = 3)
    (h : ∀ i, 0 < p i → C ≤ v i ∧ v i ≤ A) (B : ℝ) :
    let J := gaussianJ p v
    let H := gaussianJ triadLaw 0
    H (B-A) ≤ J B ∧ deriv J B ≤ deriv H (B-C) ∧
      deriv (deriv H) (B-A) ≤ deriv (deriv J) B := by
  dsimp only
  have hk := nearKernel hp v
  have hg := nearKernel triadLaw_prob 0
  have hw := fun t => tri8_kernel hn h t B
  refine ⟨tri8_order_integral (f := gaussianOmega) (hg.2.2 (B-A)) (hk.2.2 B)
    (fun t => (gaussianOmega_pos t).le) (fun t => (hw t).1),?_,?_⟩
  · obtain ⟨hi,ei⟩ := momentZone_first hk B
    obtain ⟨hj,ej⟩ := momentZone_first hg (B-C)
    change deriv (momentZoneJ (gaussianK p v)) B ≤
      deriv (momentZoneJ (gaussianK triadLaw 0)) (B-C)
    rw [ei.deriv,ej.deriv]
    exact tri8_order_integral (f := fun t => gaussianOmega t * millsL t) hi hj
      (fun t => (mul_pos (gaussianOmega_pos t) (millsL_pos t)).le) (fun t => (hw t).2)
  obtain ⟨hi,ei⟩ := momentZone_second hg (B-A)
  obtain ⟨hj,ej⟩ := momentZone_second hk B
  change deriv (deriv (momentZoneJ (gaussianK triadLaw 0))) (B-A) ≤
    deriv (deriv (momentZoneJ (gaussianK p v))) B
  rw [ei.deriv,ej.deriv]
  exact tri8_order_integral (f := fun t => gaussianOmega t * millsQ t) hi hj
    (fun t => (mul_pos (gaussianOmega_pos t) (millsQ_pos t)).le) (fun t => (hw t).1)

end Selection
