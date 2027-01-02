import Run18OrderAreaKernel

/-! At every point other than the limiting endpoints, membership of the moving interval stabilizes. This also covers collapsed intervals. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}
variable {s t u' v : ℝ} {ι : Type*} {F : Filter ι} {B X Y : ι → ℝ}

theorem orderarea18_eventually (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y))
    (hs : s ≠ x) (ht : s ≠ y) : ∀ᶠ j in F, s ∈ Ioo (X j) (Y j) ↔ s ∈ Ioo x y := by
  have hl : ∀ᶠ j in F, X j < s ↔ x < s := by
    rcases lt_or_gt_of_ne hs with h|h
    · filter_upwards [hx.eventually (Ioi_mem_nhds h)] with j hj
      exact iff_of_false (not_lt_of_ge (mem_Ioi.mp hj).le) (not_lt_of_ge h.le)
    filter_upwards [hx.eventually (Iio_mem_nhds h)] with j hj
    exact iff_of_true hj h
  have hr : ∀ᶠ j in F, s < Y j ↔ s < y := by
    rcases lt_or_gt_of_ne ht with h|h
    · filter_upwards [hy.eventually (Ioi_mem_nhds h)] with j hj
      exact iff_of_true hj h
    filter_upwards [hy.eventually (Iio_mem_nhds h)] with j hj
    exact iff_of_false (not_lt_of_ge (mem_Iio.mp hj).le) (not_lt_of_ge h.le)
  filter_upwards [hl,hr] with j hj hk
  exact and_congr hj hk

theorem orderarea18_ae (x : ℝ) : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) (log n))), s ≠ x := by
  apply ae_restrict_of_ae
  simp [ae_iff]

end Selection
