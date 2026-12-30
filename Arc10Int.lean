import Slide10Reduction

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def arc10W (x t : ℝ) := gaussianOmega t * gaussianPhi (t-x)
def arc10I (x : ℝ) (S : Set ℝ) (g : ℝ → ℝ) :=
  ∫ t, S.indicator (fun u => arc10W x u * g u) t

theorem arc10_W (x t : ℝ) : 0 < arc10W x t :=
  mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)

theorem arc10_integrable {x : ℝ} (hx : 0 ≤ x) {S : Set ℝ} (hs : MeasurableSet S)
    {f : ℝ → ℝ} (hf : Pg9 f) :
    Integrable (S.indicator (fun u => arc10W x u * f u)) := by
  apply Integrable.indicator _ hs
  simpa only [osc9Density,arc10W,mul_one] using cap10_int hx (p := fun _ => 1)
    monotone_const (fun _ => zero_le_one) ⟨1,by rintro _ ⟨t,rfl⟩; exact le_rfl⟩ hf

theorem arc10_scale (x C : ℝ) (S : Set ℝ) (g : ℝ → ℝ) :
    cap10Int x (slide10Ray S C) g = C * arc10I x S g := by
  rw [cap10Int,arc10I,← integral_mul_left]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S
  · simp only [osc9Density,slide10Ray,indicator_of_mem ht,arc10W]
    ring
  simp [osc9Density,slide10Ray,ht]

theorem arc10_cut {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : Pg9 f)
    {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (h1 : ∀ t ∈ S, t ∉ T → f t ≤ 0) (h2 : ∀ t ∈ T, t ∉ S → 0 ≤ f t) :
    arc10I x S f ≤ arc10I x T f := by
  apply integral_mono (arc10_integrable hx hs hf) (arc10_integrable hx ht hf)
  intro t
  by_cases hu : t ∈ S <;> by_cases hv : t ∈ T
  · simp [hu,hv]
  · rw [indicator_of_mem hu,indicator_of_not_mem hv]
    exact mul_nonpos_of_nonneg_of_nonpos (arc10_W x t).le (h1 t hu hv)
  · rw [indicator_of_not_mem hu,indicator_of_mem hv]
    exact mul_nonneg (arc10_W x t).le (h2 t hv hu)
  simp [hu,hv]

end Selection
