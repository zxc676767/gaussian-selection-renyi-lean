import Run18RateCostWindow
import Run18RateFixResult

/-! Weighted derivative error for moving logarithmic arguments, including arguments that tend to infinity inside the window. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratecost18_weighted (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, |g i| ≤ 2*ratescale18L (b i)) :
    Tendsto (fun i => ratecost18D (b i) (g i) / ((g i)^2+1)) F (𝓝 0) := by
  choose d hd he using fun i => tailtay18_pick (b i) (g i)
  have hh : ∀ᶠ i in F, |d i*g i| ≤ 2*ratescale18L (b i) := by
    filter_upwards [hg] with i hi
    rw [abs_mul,abs_of_pos (hd i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd i).2.le).trans hi
  have hl := (ratequant18_result hb).sub_const ratequant18A
  rw [sub_self] at hl
  have h1 := tailtay18_mul_zero (g:=fun i => g i / ((g i)^2+1))
    (Eventually.of_forall fun i => (ratecost18_abs (g i)).1) hl
  have h2 := tailtay18_mul_zero (g:=fun i => (g i)^2 / ((g i)^2+1))
    (Eventually.of_forall fun i => (ratecost18_abs (g i)).2) (ratefix18_result hb hh)
  have ht := h1.add h2
  rw [zero_add] at ht
  have hw := (horizon18_escape centerlaw18_z hb (ratefix18_window hb hg).1).eventually
    (eventually_gt_atTop 0)
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),hw] with i hi hk hx
  rw [ratecost18D,he i ⟨hi,hk,hx⟩]
  ring

end Selection
