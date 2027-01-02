import Run18CenterErrorSmall

/-! The logarithmic scale controlling the first displacement of the transition masses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratescale18L (u : ℝ) := log (1/u)

def ratescale18R (u : ℝ) := u * ratescale18L u ^ 2

theorem ratescale18_top (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => ratescale18L (b i)) F atTop := by
  simpa only [ratescale18L,one_div,Function.comp_def] using
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hb))

theorem ratescale18_pos (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, 0 < ratescale18R (b i) := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (ratescale18_top hb).eventually (eventually_gt_atTop 0)] with i hi hl
  exact mul_pos hi (pow_pos hl _)

theorem ratescale18_zero (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => ratescale18R (b i)) F (𝓝 0) := centererr18_log hb

theorem ratescale18_inv (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (ratescale18L (b i))⁻¹) F (𝓝 0) :=
  (ratescale18_top hb).inv_tendsto_atTop

end Selection
