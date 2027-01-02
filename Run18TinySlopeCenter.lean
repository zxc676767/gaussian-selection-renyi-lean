import Run18TinySlopeBase

/-! The positive second-order coefficient of the central derivative fixes the sign exactly, including at the left endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinyslope18_center (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, 0 < centererr18V (b i) (centerlaw18K (b i)) := by
  filter_upwards [(ratequant18_result hb).eventually (lt_mem_nhds ratequant18_pos),
    ratescale18_pos hb] with i hi hr
  have ht : 0 < tailtay18A (b i) := (div_pos_iff_of_pos_right hr).mp hi
  rw [tailtay18A] at ht
  exact pos_of_mul_pos_right ht (by positivity)

theorem tinyslope18_mono (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, StrictMonoOn (tinyslope18H (b i)) (Ici (centerlaw18K (b i))) := by
  obtain ⟨z,hz⟩ := eventually_atTop.1 tinyslope18_sign
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_ge_atTop z),
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),
    (centerlaw18_center hb).eventually (lt_mem_nhds horizon18_root.1),
    (tendsto_nhdsWithin_iff.mp hb).2] with i hi hk hq hu
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ hx => (tinyslope18_d _ (hk.trans_le hx)).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  rw [(tinyslope18_d _ (hk.trans hx)).deriv]
  exact mul_pos (hz x (hi.trans hx.le) (b i)
    (hq.le.trans (mul_le_mul_of_nonneg_left hx.le (le_of_lt hu)))) (exp_pos _)

end Selection
