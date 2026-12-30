import Short9Inner
import Pg9Functions

/-! A cubic envelope for a one-sided law in Mills coordinates.
The three ranges use a common tangent at curvature 3/4.
Only a linear function of mean zero is added to the integrand. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def power10Obj (m t : ℝ) :=
  m*wr9R t + (-3*m^2+3)*millsQ t + (3*m^3-3*m)*millsL t + (3-m^4)

theorem power10_expansion (m t : ℝ) :
    power10Obj m t =
      m*(millsL t-m)^3 + 3*(millsL t-m)^2 +
      (m*(gaussianOmega t*millsQ t) + (3*m*(millsL t-m)+3)*(1-millsV t)) := by
  have he : wr9R t = (millsL t)^3-3*millsL t*millsV t+gaussianOmega t*millsQ t := by
    rw [wr9R,div_eq_iff (millsL_pos t).ne']
    unfold wr9_r millsQ millsV
    ring
  rw [power10Obj,he]
  unfold millsQ
  ring

theorem power10_small {m t : ℝ} (hm : 0 < m) (hu : m ≤ 3) (ht : 2.3 ≤ t) :
    m*(gaussianOmega t*millsQ t) + (3*m*(millsL t-m)+3)*(1-millsV t) ≤
    0.62 + 3*m*(1-millsV (millsX m))*(millsL t-m) := by
  have hw : gaussianOmega 2.3 < 0.0294 :=
    short9_inner_omega (k := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq := moment_value_tail (b := 0.069) (C := 0.133) ht (by norm_num) hw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [(gaussianOmega_second t).deriv] at hq
  have hv : 1-millsV t ≤ 0.069 :=
    (moment_v_upper (by norm_num) ht hw).trans (by norm_num)
  have ha : (millsL t-m)*(millsV t-millsV (millsX m)) ≥ 0 := by
    rcases le_total (millsX m) t with h|h
    · exact mul_nonneg (sub_nonneg.mpr ((millsL_x hm).symm.trans_le (millsL_strict.monotone h)))
        (sub_nonneg.mpr (moment_v_mono h))
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((millsL_strict.monotone h).trans_eq (millsL_x hm)))
      (sub_nonpos.mpr (moment_v_mono h))
  linarith only [hv,hu,mul_le_mul_of_nonneg_left hq.le hm.le,mul_nonneg hm.le ha]

theorem power10_budget {d m : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.62) (hm : 0 < m) (h5 : m ≤ 5) :
    ∃ C A : ℝ,
      m*(1.305*d-3*d^2+2*d^3)+3*(d-d^2)+C ≤ 1.87 ∧
      ∀ t : ℝ, 3 ≤ m ∨ 2.3 ≤ t →
        power10Obj m t ≤ m*(millsL t-m)^3 + 3*(millsL t-m)^2 + (C+A*(millsL t-m)) := by
  have h : 0 ≤ 1.305*d-3*d^2+2*d^3 := by
    linarith only [hd,mul_nonneg hd (sq_nonneg (d-0.75))]
  rcases lt_or_ge m 3 with h3|h3
  · refine ⟨0.62,3*m*(1-millsV (millsX m)),?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right h3.le h,hu,
        mul_nonneg (show 0 ≤ 1.16-d by linarith only [hu]) (sq_nonneg (d-0.42))]
    intro t ht
    rw [power10_expansion]
    exact add_le_add le_rfl (power10_small hm h3.le (ht.resolve_left h3.not_le))
  rcases le_total m 4 with h4|h4
  · refine ⟨0.4,0,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right h4 h,hd,
        mul_nonneg (show 0 ≤ 1.055-d by linarith only [hu]) (sq_nonneg (d-0.41))]
    intro t _
    rw [power10_expansion,zero_mul,add_zero]
    exact add_le_add le_rfl (short9_inner_correction h3 t)
  refine ⟨0.28,0,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h5 h,hd,
      mul_nonneg (show 0 ≤ 1.006-d by linarith only [hu]) (sq_nonneg (d-0.397))]
  intro t _
  rw [power10_expansion,zero_mul,add_zero]
  exact add_le_add le_rfl (short9_dual_correction (by linarith only [h4]) t)

end Selection
