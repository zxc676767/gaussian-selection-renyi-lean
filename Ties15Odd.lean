import Ties15Plane

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

def Order15 (f : ℂ → ℂ) (n : ℕ) :=
  ∃ a : ℂ → ℂ, ContinuousAt a 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), f z = z^n*a z

variable {s : Set ℂ} {f : ℂ → ℂ}

theorem odd15_even (hs : s ∈ 𝓝 (0:ℂ)) (hf : DifferentiableOn ℂ f s)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), f (-z) = f z) : deriv f 0 = 0 := by
  have h := (hf.differentiableAt hs).hasDerivAt
  have hm : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id' _).neg
  have h0 : HasDerivAt f (deriv f 0) (-0) := by rwa [neg_zero]
  have h' : HasDerivAt f ((-1) * deriv f 0) 0 :=
    (h0.scomp 0 hm).congr_of_eventuallyEq (by
      filter_upwards [he] with z hz using hz.symm)
  have heq := h.unique h'
  linear_combination heq / 2

theorem odd15_cube (hs : s ∈ 𝓝 (0:ℂ)) (hf : DifferentiableOn ℂ f s)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), f (-z) = -f z) (hd : deriv f 0 = 0) :
    Order15 f 3 := by
  have h₀ : f 0 = 0 := by
    have h := he.self_of_nhds
    rw [neg_zero] at h
    linear_combination h / 2
  let g := dslope f 0
  let h := dslope g 0
  have hg : DifferentiableOn ℂ g s := (Complex.differentiableOn_dslope hs).mpr hf
  have hh : DifferentiableOn ℂ h s := (Complex.differentiableOn_dslope hs).mpr hg
  have hg₀ : g 0 = 0 := (dslope_same _ _).trans hd
  have hh₀ : h 0 = 0 := by
    rw [show h 0 = deriv g 0 from dslope_same _ _]
    apply odd15_even hs hg
    filter_upwards [he] with z hz
    by_cases hz' : z = 0
    · simp [hz']
    simp only [g,dslope_of_ne _ (neg_ne_zero.mpr hz'),dslope_of_ne _ hz',
      slope_def_field,hz,h₀,sub_zero,neg_div_neg_eq]
  refine ⟨dslope h 0,((Complex.differentiableOn_dslope hs).mpr hh).continuousOn.continuousAt hs,?_⟩
  have aux (k : ℂ → ℂ) (hk : k 0 = 0) (z : ℂ) : k z = z * dslope k 0 z := by
    simpa only [hk,sub_zero,smul_eq_mul] using (sub_smul_dslope k 0 z).symm
  filter_upwards with z
  calc
    f z = z*g z := aux f h₀ z
    _ = z*(z*h z) := by rw [aux g hg₀]
    _ = z^3*dslope h 0 z := by rw [aux h hh₀]; ring

end Selection
