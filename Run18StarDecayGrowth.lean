import Run18StarPowerWindow

/-! Convert a condition on the exponential growth rate of the
alphabet into a moving upper bound by a fixed power of the radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {k a r u d : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {m : ℝ}

variable {N : ι → ℕ} {c : ℝ}

theorem star18_growth (hb : Tendsto b F (𝓝[>] 0))
    (hl : Tendsto (fun i => b i * log (N i)) F (𝓝 c))
    (hc : c / horizon18Z < a) :
    ∀ᶠ i in F, (N i : ℝ) ≤ exp (a*centerlaw18K (b i)) := by
  have hv := ((centerlaw18_center hb).const_mul a).sub hl
  have hp : 0 < a * horizon18Z - c :=
    sub_pos.mpr ((div_lt_iff₀ centerlaw18_z).mp hc)
  filter_upwards [hv.eventually (lt_mem_nhds hp),(tendsto_nhdsWithin_iff.mp hb).2]
    with i hi hu
  have hu' : 0 < b i := hu
  apply le_trans (Real.le_exp_log _)
  apply exp_le_exp.mpr
  apply le_of_mul_le_mul_left _ hu'
  linarith only [hi]

theorem star18_slack (hc : 2*(c/horizon18Z)+r < 4/3) :
    ∃ a, c/horizon18Z < a ∧ 2*a+r < 4/3 := by
  obtain ⟨a,h1,h2⟩ := exists_between
    (show c/horizon18Z < (4/3-r)/2 by linarith only [hc])
  exact ⟨a,h1,by linarith only [h2]⟩

end Selection
