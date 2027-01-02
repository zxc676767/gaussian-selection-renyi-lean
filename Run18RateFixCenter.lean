import Run18RateFixBase
import Run18RateScaleResult

/-! Both the exact center and the order increment allow the required little-oh control. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratefix18_center (hb : Tendsto b F (𝓝[>] 0)) :
    RateFix18 F b (fun i => b i * centerlaw18K (b i)) horizon18Z := by
  have ht := (ratescale18_q hb).neg
  rw [neg_zero] at ht
  refine ⟨centerlaw18_center hb,ht.congr' ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2] with i hi
  rw [centerlaw18_identity hi]
  ring

theorem ratefix18_small (hb : Tendsto b F (𝓝[>] 0)) :
    RateFix18 F b b 0 := by
  exact ⟨(tendsto_nhdsWithin_iff.mp hb).1,by simpa only [sub_zero] using ratescale18_div hb⟩

theorem ratefix18_window (hb : Tendsto b F (𝓝[>] 0)) (hg : ∀ᶠ i in F,
    |g i| ≤ 2*ratescale18L (b i)) :
    RateFix18 F b (fun i => b i * (centerlaw18K (b i) + g i)) horizon18Z := by
  have h : Tendsto (fun i => b i * g i / ratescale18R (b i)) F (𝓝 0) := by
    have ht := (ratescale18_log hb).const_mul 2
    rw [mul_zero] at ht
    have hv := ht.neg
    rw [neg_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv ht ?_ ?_
    · filter_upwards [hg,(tendsto_nhdsWithin_iff.mp hb).2,ratescale18_pos hb] with i hi hu hr
      rw [← mul_div_assoc,← neg_div]
      apply div_le_div_of_nonneg_right _ hr.le
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (le_of_lt hu)]
    filter_upwards [hg,(tendsto_nhdsWithin_iff.mp hb).2,ratescale18_pos hb] with i hi hu hr
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).2 (le_of_lt hu)]
  have hh := h.mul (ratescale18_zero hb)
  rw [zero_mul] at hh
  have H : RateFix18 F b (fun i => b i * g i) 0 := by
    refine ⟨hh.congr' ?_,by simpa only [sub_zero] using h⟩
    filter_upwards [ratescale18_pos hb] with i hi
    rw [div_mul_cancel₀ _ hi.ne']
  simpa only [mul_add,add_zero] using (ratefix18_center hb).add H

end Selection
