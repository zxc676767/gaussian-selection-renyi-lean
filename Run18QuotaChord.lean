import RenyiLaw

/-! Two symmetric evaluations of a strict convexity inequality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {u x a : ℝ} {s : Set ℝ} {f : ℝ → ℝ}

theorem quota18_weights (hx : x ∈ Ioo u (1-u)) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c+d=1 ∧
      c*u+d*(1-u) = x ∧ d*u+c*(1-u) = 1-x := by
  have hp := sub_pos.mpr (show u < 1-u from hx.1.trans hx.2)
  refine ⟨(1-u-x)/(1-u-u),(x-u)/(1-u-u),div_pos (sub_pos.mpr hx.2) hp,
    div_pos (sub_pos.mpr hx.1) hp,?_,?_,?_⟩ <;>
    field_simp [hp.ne'] <;> ring

theorem quota18_strict (hf : StrictConvexOn ℝ s f)
    (hu : u ∈ s) (hv : 1-u ∈ s) (hx : x ∈ Ioo u (1-u)) :
    f x + f (1-x) < f u + f (1-u) := by
  obtain ⟨c,d,hc,hd,hs,he,he'⟩ := quota18_weights hx
  have hn := (hx.1.trans hx.2).ne
  have h := hf.2 hu hv hn hc hd hs
  have k := hf.2 hu hv hn hd hc ((add_comm d c).trans hs)
  simp only [smul_eq_mul, he, he'] at h k
  linarith only [h,k,congrArg (fun t => t * (f u + f (1-u))) hs]

theorem quota18_power (ha : 1 < a) (hu : 0 ≤ u) (hv : u ≤ 1) (hx : x ∈ Ioo u (1-u)) :
    x^a + (1-x)^a < u^a + (1-u)^a :=
  quota18_strict (strictConvexOn_rpow ha) hu (sub_nonneg.mpr hv) hx

end Selection
