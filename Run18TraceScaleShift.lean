import Run18TraceScalePrice

/-! Choose an auxiliary length depending only on the order. Its product with the curvature bound vanishes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trscale18J (u : ℝ) := (centerlaw18K u ^ 3)⁻¹

def trscale18B (x u : ℝ) := |tailcurve18D u| * (2/x)

theorem trscale18_pos (hk : 0 < centerlaw18K u) : 0 < trscale18J u :=
  inv_pos.mpr (pow_pos hk _)

theorem trscale18_shift (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => trscale18J (b i)) F (𝓝 0) := by
  have hh := (tendsto_inv_atTop_zero.comp (centerlaw18_escape hb)).pow 3
  simpa only [trscale18J,Function.comp_apply,inv_pow,zero_pow (by decide : 3 ≠ 0)] using hh

theorem trscale18_product (hb : Tendsto b F (𝓝[>] 0)) (x : ℝ) :
    Tendsto (fun i => trscale18B x (b i)*trscale18J (b i)) F (𝓝 0) := by
  have hl := ((tailcorr18_price hb).abs.mul
    (tendsto_inv_atTop_zero.comp (centerlaw18_escape hb))).mul_const (2/x)
  rw [mul_zero,zero_mul] at hl
  apply hl.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  dsimp only [Function.comp_apply,trscale18J,trscale18B]
  rw [trscale18_identity hi,abs_mul,abs_of_nonneg (sq_nonneg (centerlaw18K (b i)))]
  rw [mul_right_comm _ (2/x)]
  congr 1
  field_simp
  ring

end Selection
