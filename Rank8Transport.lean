import DualCdf
import GaussianExtrema

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace Selection
variable {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ}

theorem rank_map_max (hp : Law p) (hq : Law q) {v : Fin n → ℝ} {w : Fin m → ℝ}
    (hh : ∀ t, gaussianK p v t = gaussianK q w t) :
    (gaussianSpace n).map (supportMax hp v) = (gaussianSpace m).map (supportMax hq w) := by
  apply ext_of_generate_finite _ (borel_eq_generateFrom_Iio (α := ℝ)) isPiSystem_Iio
  · rintro _ ⟨t,rfl⟩
    rw [Measure.map_apply (supportMax_meas hp v) measurableSet_Iio,
      Measure.map_apply (supportMax_meas hq w) measurableSet_Iio]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (supportMax_cdf hp v t).trans ((hh t).trans (supportMax_cdf hq w t).symm)
  rw [Measure.map_apply (supportMax_meas hp v) MeasurableSet.univ,
    Measure.map_apply (supportMax_meas hq w) MeasurableSet.univ]
  simp

def SameMasses (p : Fin n → ℝ) (q : Fin m → ℝ) :=
  ∃ e : ↥(positiveSupport p) ≃ ↥(positiveSupport q), ∀ i : ↥(positiveSupport p), p i = q (e i)

theorem SameMasses.symm (h : SameMasses p q) : SameMasses q p := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun i => by simpa using (he (e.symm i)).symm⟩

theorem rank_sum_attach (hp : Law p) (f : Fin n → ℝ) (h : ∀ i, p i = 0 → f i = 0) :
    ∑ i, f i = ∑ i : ↥(positiveSupport p), f i := by
  change _ = ∑ i ∈ (positiveSupport p).attach, f i
  rw [Finset.sum_attach]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact h i (le_antisymm (le_of_not_gt (mt mem_positiveSupport.mpr hi)) (hp.1 i))

theorem rank_cost_dist [NeZero n] [NeZero m] (hp : Law p) (hq : Law q)
    {r : Fin n → Fin n} {s : Fin m → Fin m} (hr : Active p r) (hs : Active q s)
    {v : Fin n → ℝ} {w : Fin m → ℝ}
    (hh : ∀ t, gaussianK p v t = gaussianK q w t) :
    faceB (gaussianSpace n) (fun i x => x i) r v =
    faceB (gaussianSpace m) (fun i x => x i) s w := by
  have h (l : ℕ) (a : Fin l → ℝ) (ha : Law a) (b : Fin l → ℝ) :
      (∫ x, supportMax ha b x ∂gaussianSpace l) =
      ∫ t : ℝ, t ∂(gaussianSpace l).map (supportMax ha b) :=
    (integral_map (supportMax_meas ha b).aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [faceB_supportMax hp hr,faceB_supportMax hq hs,h n p hp v,h m q hq w,rank_map_max hp hq hh]

end Selection
