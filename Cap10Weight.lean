import Cap10Shape
import Cap10Left

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def cap10Free (p : ℝ → ℝ) (t : ℝ) := ∃ u < t, 0 < p u

def cap10Tilt (x : ℝ) (p W : ℝ → ℝ) (A : ℝ) :=
  {t | cap10Free p t}.indicator (fun t => p t*W (osc9Z x t)/A)

variable {x A : ℝ} {p W f : ℝ → ℝ}

theorem cap10_weight_pos (h : Cap10Law x p) [IsProbabilityMeasure (osc9Measure x p)]
    (hg : Pg9 (fun t => W (osc9Z x t))) (hw : ∀ z ∈ mix9Domain x p, 0 < W z) :
    0 < ∫ t, W (osc9Z x t) ∂osc9Measure x p := by
  have hd := osc9_domain x h.mono
  have hi := hg.integral h.offset h.mono h.nn h.bdd
  have ha : ∀ᵐ t ∂osc9Measure x p, 0 < W (osc9Z x t) := by
    have he : ∀ᵐ t ∂osc9Measure x p, (∃ u < t, 0 < p u) ∨ p t = 0 :=
      (withDensity_absolutelyContinuous _ _).ae_le (mix9_interior h.nn)
    filter_upwards [he,hd.carried] with t ht hu
    exact hw _ ⟨t,rfl,ht.resolve_right (ne_of_gt hu)⟩
  refine (integral_pos_iff_support_of_nonneg_ae (ha.mono fun _ ht => ht.le) hi).mpr ?_
  by_contra! he
  have ht := ae_iff.mpr (show osc9Measure x p
    {t | ¬ W (osc9Z x t) = 0} = 0 from nonpos_iff_eq_zero.mp he)
  obtain ⟨t,hs,hr⟩ := (ha.and ht).exists
  exact hs.ne' hr

theorem cap10_weight_integral (h : Cap10Law x p) (W g : ℝ → ℝ) (A : ℝ) :
    cap10Int x (cap10Tilt x p W A) g = (∫ t, g t*W (osc9Z x t) ∂osc9Measure x p)/A := by
  rw [cap10_convert x h.mono h.nn,cap10Int,cap10Int,← integral_div]
  apply integral_congr_ae
  filter_upwards [mix9_interior h.nn] with t ht
  by_cases hv : cap10Free p t
  · rw [osc9Density,cap10Tilt,indicator_of_mem (show t ∈ {u | cap10Free p u} from hv),osc9Density]
    ring
  have ht' := ht.resolve_left hv
  simp [osc9Density,cap10Tilt,hv,ht']

end Selection
