import Run18TailEnvelopeTilt
import Run18TailTaylorScale

/-! A uniform bound for the scaled second derivative, and a
separate smallness bound for the linear term at the center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


theorem tailenv18_half (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ t ≥ centerlaw18K (b i),
      |tailtay18B (b i) t| ≤ (horizon18Z+2)/2 := by
  filter_upwards [tailenv18_curve hb,tailenv18_tilt hb] with i hi hh
  intro t ht
  have he := add_le_add (hi t ht) (hh t ht)
  rw [tailtay18B,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),centererr18W,mul_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [show horizon18Z+2 = 1+(horizon18Z+1) by ring]
  exact he

theorem tailenv18_linear (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, |tailtay18A (b i)| ≤ 1 := by
  have hh := (centererr18_slope hb).abs
  rw [abs_zero] at hh
  exact (hh.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hi => le_of_lt hi

end Selection
