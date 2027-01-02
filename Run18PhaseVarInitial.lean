import Run18PhaseVarLeft

/-! The derivative on a strictly increasing analytic segment is integrable right up to a singular left endpoint. Its absolute integral is the endpoint increment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phasevar18_initial (ha : 0 < a) (ht : Tendsto F (𝓝[>] 0) (𝓝 z))
    (hd : ∀ t ∈ Ioc (0:ℝ) a, DifferentiableAt ℝ F t)
    (hm : StrictMonoOn F (Ioo 0 a)) :
    IntervalIntegrable (deriv F) volume 0 a ∧
    (∫ t in (0:ℝ)..a, |deriv F t|) = F a - z := by
  have hc := phasevar18_left ht (fun t h => (hd t h).continuousAt)
  have he (t : ℝ) (h : t ∈ Ioo (0:ℝ) a) : HasDerivAt (phasevar18Left F z) (deriv F t) t :=
    (hd t ⟨h.1,h.2.le⟩).hasDerivAt.congr_of_eventuallyEq (phasevar18_germ F z h.1)
  have hp (t : ℝ) (h : t ∈ Ioo (0:ℝ) a) : 0 ≤ deriv F t := by
    apply ge_of_tendsto (hd t ⟨h.1,h.2.le⟩).hasDerivAt.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h.2)] with x hx
    have htx : t+x ∈ Ioo (0:ℝ) a := ⟨add_pos h.1 hx.1,by linarith only [hx.2]⟩
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hx.1.le) (sub_nonneg.mpr (hm h htx
      (lt_add_of_pos_right _ hx.1)).le)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc he hp)
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hc he hi
  rw [phasevar18Left,if_neg ha.ne',phasevar18Left,if_pos rfl] at hv
  refine ⟨hi,(rootmass18_congr ha.le ?_ ⟨hi,hv⟩).2⟩
  exact fun t h => (abs_of_nonneg (hp t h)).symm

end Selection
