import Run18TailEnvelopeGrowth

/-! An explicit multiple of log squared suffices on the small
interval used for the endpoint comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


def tailenv18L := (horizon18Z+4)/2

theorem tailenv18_pos : 0 < tailenv18L := by
  unfold tailenv18L
  linarith only [centerlaw18_z]

theorem tailenv18_endpoint (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ y ∈ Ioc (0:ℝ) (exp (-1)),
      |tailtay18T (b i) (-log y)| ≤ tailenv18L * (log y)^2 := by
  have hr : Tendsto (fun i => (0:ℝ)/centerlaw18K (b i)) F (𝓝 0) := by
    simp only [zero_div]
    exact tendsto_const_nhds
  filter_upwards [tailenv18_log hb (r := fun _ => 0) (fun _ => le_rfl) hr] with i hi
  intro y hy
  have he := hi y ⟨hy.1,hy.2.trans (exp_le_exp.mpr (by norm_num))⟩
  have hl : log y ≤ -1 := (log_le_iff_le_exp hy.1).mpr hy.2
  refine he.trans ?_
  rw [abs_of_nonpos (by linarith only [hl] : log y ≤ 0),tailenv18L]
  linarith only [mul_nonneg (show 0 ≤ -log y by linarith only [hl])
    (show 0 ≤ -log y-1 by linarith only [hl])]

end Selection
