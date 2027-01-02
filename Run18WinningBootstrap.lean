import Run18WinningRate
import Run18WinningPower

/-! Passing from a positive lower bound on b x to exact decay,
using the strictly positive information per unit squared distance. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {x t a z d b : ι → ℝ} {A c q v : ℝ}

theorem winning18_vanish (hc : 0 < c) (hb : ∀ᶠ i in F, 0 < b i)
    (hx : Tendsto x F atTop) (he : ∀ᶠ i in F, c ≤ b i * x i)
    (hp : ∀ᶠ i in F, 0 < z i) {w : ℝ} (hw : 0 < w)
    (hz : Tendsto (fun i => -log (z i)/(x i)^2) F (𝓝 w)) :
    Tendsto (fun i => (z i)^(b i)) F (𝓝 0) := by
  have hl : Tendsto (fun i => b i * (-log (z i))) F atTop := by
    refine tendsto_atTop_mono' _ ?_ (hx.const_mul_atTop (mul_pos (half_pos hw) hc))
    filter_upwards [hb,hx.eventually (eventually_gt_atTop (0:ℝ)),he,
      hz.eventually (le_mem_nhds (half_lt_self hw))] with i hi hi' he' hz'
    have hh := (le_div_iff₀ (sq_pos_of_pos hi')).mp hz'
    calc
      _ ≤ w/2 * (b i*x i) * x i := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he' (half_pos hw).le) hi'.le
      _ = b i * (w/2 * (x i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hi.le
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl).congr' ?_
  filter_upwards [hp] with i hi
  rw [Function.comp_apply,Real.rpow_def_of_pos hi,mul_neg,neg_neg,mul_comm]

theorem winning18_fast (j m : ℕ) (hb : Tendsto b F (𝓝 0))
    (hp : ∀ᶠ i in F, 0 < b i) (hc : 0 < c)
    (hx : ∀ᶠ i in F, c ≤ b i*x i) (hd : Tendsto d F (𝓝 v))
    (hd' : ∀ᶠ i in F, 0 ≤ d i) (hz : ∀ᶠ i in F, z i = winning18V j m (d i) (x i)) :
    Tendsto (fun i => (z i)^(b i)) F (𝓝 0) := by
  have ht := winning18_escape hb hp hc hx
  have hw : 0 < winning18C ((j:ℝ)+1) := by unfold winning18C; positivity
  refine winning18_vanish hc hp ht hx ?_ hw ?_
  · filter_upwards [ht.eventually (eventually_ge_atTop (0:ℝ)),hd',hz] with i hi hv he
    rw [he]
    exact (winning18_cost j m hv hi).1
  refine (winning18_limit j m ht hd hd').congr' ?_
  filter_upwards [hz] with i he
  rw [he]

end Selection
