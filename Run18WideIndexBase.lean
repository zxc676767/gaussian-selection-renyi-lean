import Run18BarrierTail
import Run18CenterLawBase

/-! Compactify the logarithmic support scale at eleven tenths and retain a one-sided width estimate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def wideindex18W (n : ℕ) (k : ℝ) := min (√(log (n:ℝ)/k)) (11/10)

theorem wideindex18_box (hk : 0 < x)
    (hg : exp (49/100*x) ≤ (n:ℝ)) : wideindex18W n x ∈ Icc (7/10:ℝ) (11/10) := by
  have hl := log_le_log (exp_pos _) hg
  rw [log_exp] at hl
  have hr := (le_div_iff₀ hk).mpr hl
  unfold wideindex18W
  exact ⟨le_min ((le_sqrt (by norm_num) ((by norm_num : (0:ℝ) ≤ 49/100).trans hr)).mpr
    (by linarith only [hr])) (by norm_num),min_le_right _ _⟩

theorem wideindex18_le (n : ℕ) (hk : 0 < x) :
    √2 * wideindex18W n x ≤ barrier18K n / √x := by
  rw [barrier18K,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_div_assoc,
    ←sqrt_div' _ hk.le]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sqrt_nonneg _)

end Selection
