import Run18ScalePowerResult

/-! Up to five powers of the Jacobian base leave a vanishing term under the sixth-order bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

theorem scalelimit18_bound (hk : k ≤ 5) (hx : 2 ≤ x) (h : x^6 * |a| ≤ b) :
    |a * (1+x)^k| ≤ 32*b/x := by
  have hp : 0 < x := by linarith
  have hw : (1+x)^k ≤ (2*x)^5 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) hk).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 5)
  rw [abs_mul,abs_of_pos (by positivity : 0 < (1+x)^k),le_div_iff₀ hp]
  calc
    _ ≤ |a| * (2*x)^5 * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) hp.le
    _ = 32 * (x^6 * |a|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem scalelimit18_weight (hk : k ≤ 5) (hb : ∀ x : ℝ, 2 ≤ x → x^6 * |p x| ≤ b) :
    Tendsto (fun x => p x * (1+x)^k) atTop (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ => 32*b/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact scalelimit18_bound hk hx (hb x hx)

end Selection
