import Run18TwinSecantDual
import Run18TwinLevelResult
import PowerGain

/-! Comparison with power increments, uniform in the multiplicities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ}

theorem twinsecant18_bound (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (hx : 0 ≤ x) (hy : x < y) :
    orbit11Power k 0 m α (1/2) y - orbit11Power k 0 m α (1/2) x ≤
      α * (m * orbit11C k 0 m (1/2) x - m * orbit11C k 0 m (1/2) y) := by
  have H := twinlevel18_shape hk hm
  have hA (r : ℝ) : 0 < orbit11A k 0 m (1/2) r := upper17_mass hk _ _ _ _ _
  have hC (r : ℝ) : 0 < orbit11C k 0 m (1/2) r := upper17_mass hk _ _ _ _ _
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := twinsecant18_total hk m x
  have h₂ := twinsecant18_total hk m y
  have hA1 : orbit11A k 0 m (1/2) y ≤ 1 := by
    have hp := mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ _) (hC y).le
    nlinarith only [h₂,hp,hk',hA y]
  have ht := power_tangent ha (hA y).le (hA x).le
  have hu : powerD α (orbit11A k 0 m (1/2) y) ≤ α :=
    mul_le_of_le_one_right (by linarith) (Real.rpow_le_one (hA y).le hA1 (sub_nonneg.mpr ha.le))
  have hv := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (H.first_strict hy).le)
  have hw := Real.rpow_le_rpow (hC y).le (H.last_strict (mem_Ici.mpr hx)
    (mem_Ici.mpr (hx.trans hy.le)) hy).le (show 0 ≤ α by linarith)
  simp only [orbit11Power,Nat.cast_zero,zero_mul,add_zero]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m : (0:ℝ) ≤ _),
    congrArg (fun t => α*t) h₁,congrArg (fun t => α*t) h₂]

theorem twinsecant18_result (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (hx : 0 ≤ x) (hy : x < y) :
    x * (orbit11Power k 0 m α (1/2) y - orbit11Power k 0 m α (1/2) x) ≤
      α * (twinray18W k m x - twinray18W k m y) := by
  letI : NeZero (k+0+m) := ⟨by omega⟩
  let B : Orbit11Block (k+0+m) k 0 m := Orbit11Block.canon (le_refl _)
  have he := B.twinsecant18_dual hk x y
  linarith only [mul_le_mul_of_nonneg_left (twinsecant18_bound ha hk hm hx hy) hx,
    mul_le_mul_of_nonneg_left he (show 0 ≤ α by linarith)]

end Selection
