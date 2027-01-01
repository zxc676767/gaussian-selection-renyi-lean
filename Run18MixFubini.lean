import Run18BinaryValue

/-! Stop-loss comparison under subtraction of an independent summand. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
namespace Selection

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Γ → ℝ}

def mix18Order (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ x, max (x-t) 0 ∂gaussianReal 0 1

theorem mix18_lower (hx : Integrable X μ) (hm : (∫ ω, X ω ∂μ) = 0)
    (ho : mix18Order μ X) (t : ℝ) :
    (∫ ω, max (t - X ω) 0 ∂μ) ≤ ∫ x, max (t-x) 0 ∂gaussianReal 0 1 := by
  have he (x : ℝ) : max (t-x) 0 = (t-x) + max (x-t) 0 := by
    rcases le_total x t with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  have hn := bin18_mean.1
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := hn
  have ha : Integrable (fun ω => t-X ω) μ := (integrable_const t).sub hx
  have hb : Integrable (fun ω => max (X ω-t) 0) μ := (hx.sub (integrable_const t)).pos_part
  have hc : Integrable (fun x => t-x) (gaussianReal 0 1) := (integrable_const t).sub hi
  have hd : Integrable (fun x => max (x-t) 0) (gaussianReal 0 1) :=
    (hi.sub (integrable_const t)).pos_part
  simp_rw [he]
  rw [integral_add ha hb, integral_add hc hd,
    integral_sub (integrable_const _) hx,integral_sub (integrable_const _) hi,
    hm,bin18_mean.2,integral_const,integral_const]
  simpa only [measure_univ] using add_le_add_left (ho t)
    ((μ Set.univ).toReal • t - 0)

theorem mix18_int (hx : Integrable X μ) (hy : Integrable Y ν) (t : ℝ) :
    Integrable (fun v => max (X v.1 - Y v.2 - t) 0) (μ.prod ν) := by
  have ha : Integrable (fun v : Ω × Γ => X v.1) (μ.prod ν) := by
    refine (integrable_prod_iff hx.1.fst).mpr ⟨Filter.Eventually.of_forall
      (fun x => integrable_const (X x)),?_⟩
    simpa [integral_const] using hx.norm
  have hb : Integrable (fun v : Ω × Γ => Y v.2) (μ.prod ν) := by
    refine (integrable_prod_iff' hy.1.snd).mpr ⟨Filter.Eventually.of_forall
      (fun y => integrable_const (Y y)),?_⟩
    simpa [integral_const] using hy.norm
  exact ((ha.sub hb).sub (integrable_const t)).pos_part

end Selection
