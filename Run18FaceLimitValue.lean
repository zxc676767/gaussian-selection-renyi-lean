import Run18FaceLimitKernel
import Run18WinningTransfer

/-! The log-score functions converge at each fixed argument on the joining face. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {j m : ℕ} {d x : ι → ℝ}

theorem facelimit18_value (hj : 0 < j) (m : ℕ)
    (hd : Tendsto d l (𝓝 0)) (hx : Tendsto x l atTop) (w : ℝ) :
    Tendsto (fun i => winning18J j m (d i) (x i) w) l
      (𝓝 (gaussianJ (nearUniform (j+1)) 0 w)) := by
  unfold winning18J gaussianJ
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => gaussianK (nearUniform j) 0 t * gaussianOmega (t-w))
    (Eventually.of_forall fun i => (facelimit18_cont j m (d i) (x i) w).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ (facelimit18_dom hj m (d i) (x i) w))
    (gaussianJ_kernel_integrable (nearUniform_law hj) 0 w)
  filter_upwards with t
  exact (facelimit18_kernel j m hd hx t).mul_const _

theorem facelimit18_log (hj : 0 < j) (m : ℕ)
    (hd : Tendsto d l (𝓝 0)) (hx : Tendsto x l atTop) (w : ℝ) :
    Tendsto (fun i => log (winning18J j m (d i) (x i) w)) l
      (𝓝 (log (gaussianJ (nearUniform (j+1)) 0 w))) :=
  (Real.continuousAt_log (gaussianJ_pos (nearUniform_law (Nat.succ_pos j)) 0 w).ne').tendsto.comp
    (facelimit18_value hj m hd hx w)

theorem facelimit18_deriv (j : ℕ) :
    HasDerivAt (fun w => log (gaussianJ (nearUniform (j+1)) 0 w)) (rankMean (j+1)) 0 := by
  have hp := nearUniform_law (Nat.succ_pos j)
  have hm := (gaussianJ_differentiable hp 0 0).hasDerivAt.log
    (gaussianJ_pos hp 0 0).ne'
  simpa only [rankMean,gaussianM,neg_zero] using hm

end Selection
