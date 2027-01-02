import Run18TailEnvelopeHalf

/-! A single curvature bound controls perturbations of both signs
whose entire segment stays above the same threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


theorem tailenv18_point (hu : 0 < u) (hx : 0 ≤ x) (hk : x < centerlaw18K u)
    (ha : |tailtay18A u| ≤ 1)
    (hb : ∀ t ≥ centerlaw18K u-x, |tailtay18B u t| ≤ (horizon18Z+2)/2)
    (hh : -x ≤ h) :
    |tailtay18T u h| ≤ |h| + h^2 * ((horizon18Z+2)/2) := by
  obtain ⟨c,hc,he⟩ := tailtay18_scaled hu (hx.trans_lt hk)
    (show 0 < centerlaw18K u+h by linarith only [hk,hh])
  have ht : centerlaw18K u-x ≤ centerlaw18K u+c*h := by
    linarith only [mul_le_mul_of_nonneg_left hh hc.1.le,
      mul_le_mul_of_nonneg_right hc.2.le hx]
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg h) ha)
    (mul_le_mul_of_nonneg_left (hb _ ht) (sq_nonneg h))

theorem tailenv18_small (hb : Tendsto b F (𝓝[>] 0)) {r : ι → ℝ}
    (hr : Tendsto (fun i => r i/centerlaw18K (b i)) F (𝓝 0)) :
    ∀ᶠ i in F, r i < centerlaw18K (b i) := by
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0),
    hr.eventually (gt_mem_nhds zero_lt_one)] with i hi hh
  exact (div_lt_one hi).mp hh

end Selection
