import Run18SteinLine
import Run18SteinSlice

/-! A coordinate Gaussian identity, including the integrability
of both sides from uniform bounds. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem stein18_int {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ := by
  exact (integrable_const B).mono' hf.measurable.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hb x))

variable {m : ℕ}

theorem stein18_cont (i : Fin (m+1)) (x : Fin m → ℝ) :
    Continuous (stein18Insert i x) := by
  apply continuous_pi
  rw [i.forall_iff_succAbove]
  exact ⟨by simp only [stein18_here]; exact continuous_id,
    fun _ => by simp [stein18Insert,continuous_const]⟩

theorem stein18_identity {m : ℕ} (i : Fin m) {f g : (Fin m → ℝ) → ℝ} {B C : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C)
    (hd : ∀ x, HasDerivAt (fun t => f (Function.update x i t)) (g x) (x i)) :
    (∫ x, f x * x i ∂gaussianSpace m) = ∫ x, g x ∂gaussianSpace m := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have ht := ((canonical_scores (m+1)).1 i).bdd_mul hf.measurable.aestronglyMeasurable
      ⟨B,fun x => by simpa only [Real.norm_eq_abs] using hb x⟩
    rw [stein18_slice i ht,stein18_slice i (stein18_int hg hc)]
    apply integral_congr_ae
    filter_upwards with x
    have he (t : ℝ) := hd (stein18Insert i x t)
    simp only [stein18_update,stein18_here] at he
    have ha := stein18_line
      ((Pg9.cn B).mono (hf.comp (stein18_cont i x)) (fun t => hb _))
      ((Pg9.cn C).mono (hg.comp (stein18_cont i x)) (fun t => hc _)) he
    simpa only [stein18_here,Function.comp_apply,mul_comm] using ha

end Selection
