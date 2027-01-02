import Run18PhaseRankResult

/-! Only interior values of the residual enter the angular phase integrals and their thresholds. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

open MeasureTheory
variable {G : ℝ → ℝ}

theorem phaserow18_kernel (he : EqOn G F (Ioo 0 1)) :
    EqOn (phasearc18R G) (phasearc18R F) (Ioo 0 1) := by
  intro t ht
  have h : G =ᶠ[𝓝 t] F := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact he hy
  rw [phasearc18R,phasearc18R,h.deriv.deriv_eq,h.deriv_eq,h.eq_of_nhds]

theorem phaserow18_tail (he : EqOn G F (Ioo 0 1)) (hx : x ∈ Ico (0:ℝ) 1) :
    phaserank18C G x = phaserank18C F x := by
  rw [phaserank18C,phaserank18C,intervalIntegral.integral_of_le hx.2.le,
    intervalIntegral.integral_of_le hx.2.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun _ ht => phaserow18_kernel he ⟨hx.1.trans_lt ht.1,ht.2⟩)

theorem phaserow18_at (he : EqOn G F (Ioo 0 1)) (j : ℕ) :
    phaserank18At G j = phaserank18At F j := by
  apply orbit11_length_congr
  intro t ht
  rw [phaserow18_tail he ⟨ht.1.le,ht.2⟩]

theorem phaserow18_set (he : EqOn G F (Ioo 0 1)) (hx : 0 ≤ x) :
    rootdepth18Set G x 1 = rootdepth18Set F x 1 := by
  ext t
  apply and_congr_right
  intro ht
  rw [he (show t ∈ Ioo (0:ℝ) 1 from ⟨hx.trans_lt ht.1,ht.2⟩)]

end Selection
