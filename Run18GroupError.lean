import Run18GroupCost
import Run18ValueSandwich
import Run18MixStep

/-! Uniform constants for the comparison with a single large mass. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def group18Error (k : ℝ) := 4*barrier18C/k + 1/(barrier18C*k)

theorem group18_decay : Tendsto group18Error atTop (𝓝 0) := by
  have hc := value18_constant
  have hid : Tendsto (fun k : ℝ => k) atTop atTop := tendsto_id
  have h₁ := (tendsto_const_nhds (x := 4*barrier18C)).div_atTop hid
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (hid.const_mul_atTop hc)
  simpa only [add_zero] using h₁.add h₂

theorem group18_charge {n : ℕ} (hn : 2 < n) :
    (n:ℝ)*clip10U (value18L (barrier18K (n-1))) ≤
      4*barrier18C/barrier18K (n-1) := by
  have hd : 1 < n-1 := by omega
  have h₁ : (n:ℝ) ≤ 2*↑(n-1:ℕ) := by exact_mod_cast (show n ≤ 2*(n-1) by omega)
  have h₂ := value18_loss hd
  have hu (z : ℝ) : 0 ≤ clip10U z := by
    rw [← bin18_stop_value]
    exact integral_nonneg fun _ => le_max_right _ _
  calc
    _ ≤ 2*↑(n-1:ℕ)*clip10U (value18L (barrier18K (n-1))) :=
      mul_le_mul_of_nonneg_right h₁ (hu _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Selection
