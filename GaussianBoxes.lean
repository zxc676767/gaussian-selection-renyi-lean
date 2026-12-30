import Canonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact interval lower bounds for standard normal probabilities.
No quadrature or floating point bounds are used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

theorem normal_interval_bound (a b : ℝ) (hab : a ≤ b) :
    ∃ d : ℝ, 0 < d ∧ ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      d * (v-u) ≤ (gaussianReal 0 1 (Ioo u v)).toReal := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    ⟨a, left_mem_Icc.mpr hab⟩ hc.continuousOn
  have hd := gaussianPDFReal_pos 0 1 x one_ne_zero
  refine ⟨_, hd, ?_⟩
  intro u v hau huv hvb
  have hi : IntegrableOn (fun _ => gaussianPDFReal 0 1 x) (Ioo u v) volume :=
    integrableOn_const.mpr (.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  have h := setIntegral_mono_on hi (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Ioo (fun y hy => isMinOn_iff.mp hx y
      ⟨hau.trans hy.1.le, hy.2.le.trans hvb⟩)
  rw [setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
    smul_eq_mul, mul_comm] at h
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal ((mul_nonneg hd.le (sub_nonneg.mpr huv)).trans h)]
  exact h

theorem normal_interval_pos {u v : ℝ} (huv : u < v) :
    0 < (gaussianReal 0 1 (Ioo u v)).toReal := by
  obtain ⟨d, hd, h⟩ := normal_interval_bound u v huv.le
  exact (mul_pos hd (sub_pos.mpr huv)).trans_le (h u v le_rfl huv.le le_rfl)

variable {n : ℕ}

theorem gaussian_box_mass (s : Fin n → Set ℝ) :
    (gaussianSpace n (univ.pi s)).toReal = ∏ l, (gaussianReal 0 1 (s l)).toReal := by
  rw [gaussianSpace, Measure.pi_pi, ENNReal.toReal_prod]

theorem gaussian_box_pos (a b : Fin n → ℝ) (hab : ∀ l, a l < b l) :
    0 < (gaussianSpace n (univ.pi (fun l => Ioo (a l) (b l)))).toReal := by
  rw [gaussian_box_mass]
  exact Finset.prod_pos fun l _ => normal_interval_pos (hab l)


/-- A common bound on shifted label probabilities throughout the strip. -/
theorem common_box_bound (c : Fin n → ℝ) :
    ∃ D : Fin n → ℝ, (∀ i, 0 < D i) ∧
      ∀ i u v, (-1 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      D i * (v - u) ≤ (gaussianReal 0 1 (Ioo (u - c i) (v - c i))).toReal := by
  choose D hd he using fun i => normal_interval_bound (-1 - c i) (1 - c i) (by linarith)
  refine ⟨D, hd, fun i u v hu huv hv => ?_⟩
  simpa only [sub_sub_sub_cancel_right] using he i (u-c i) (v-c i)
    (sub_le_sub_right hu _) (sub_le_sub_right huv _) (sub_le_sub_right hv _)

end Selection
