import Cap10Shift
import Cap10Left

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def cap10Upper := 1 / (gaussianOmega 9 * gaussianPhi (-2))

theorem Cap10Law.right {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) : p 8 ≤ cap10Upper := by
  let w := gaussianOmega 9 * gaussianPhi (-2) * p 8
  have hn := cap10_nn x h.nn
  have hu : ∫ t in Icc (8:ℝ) 9, w ≤ ∫ t, osc9Density x p t := by
    rw [← integral_indicator measurableSet_Icc]
    have hi : Integrable (Set.indicator (Icc (8:ℝ) 9) (fun _ => w)) volume :=
      (integrableOn_const.mpr (Or.inr measure_Icc_lt_top) : IntegrableOn (fun _ => w) (Icc (8:ℝ) 9)).integrable_indicator measurableSet_Icc
    apply integral_mono hi (cap10_density_int h.offset h.mono h.nn h.bdd)
    intro t
    by_cases ht : t ∈ Icc (8:ℝ) 9
    · rw [indicator_of_mem ht]
      have he : -2 ≤ t-x := by linarith only [h.x_le,ht.1]
      exact mul_le_mul
        (mul_le_mul (gaussianOmega_strictAnti.antitone ht.2)
          (gaussianPhi_strict.monotone he) (gaussianPhi_pos _).le (gaussianOmega_pos _).le)
        (h.mono ht.1) (h.nn _) (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le
    rw [indicator_of_not_mem ht]
    exact hn t
  rw [h.mass,setIntegral_const,Real.volume_Icc,smul_eq_mul] at hu
  norm_num at hu
  exact (le_div_iff₀ (mul_pos (gaussianOmega_pos 9) (gaussianPhi_pos (-2)))).mpr
    (by rw [mul_comm]; exact hu)

theorem cap10_zgap {x : ℝ} (hx : 0 ≤ x) : gaussianOmega 8 ≤ osc9Z x 8 - osc9Z x 7 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (osc9Z x)
    (fun t => gaussianOmega (t-x)) (by norm_num : (7:ℝ) < 8)
    (pg9_Z x).1.continuousOn (fun t _ => osc9_zdiff _ _)
  norm_num at he
  exact (gaussianOmega_strictAnti.antitone (show t-x ≤ 8 by linarith only [hx,ht.2])).trans_eq he

def cap10B := max cap10Upper (exp (log cap10Upper +
  (log cap10Upper-log (1/6))*(-log (gaussianPhi (-2)))/gaussianOmega 8))

theorem Cap10Law.uniform {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) (t : ℝ) :
    p t ≤ cap10B := by
  have ha : ∃ u < (7:ℝ), 0 < p u := ⟨6,by norm_num,lt_of_lt_of_le (by norm_num) h.left⟩
  have he : -2 ≤ 8-x := by linarith only [h.x_le]
  exact cap10_tail h.mono h.bend ha (by norm_num : (7:ℝ) < 8) (by norm_num : 0 < (1:ℝ)/6)
    (h.left.trans (h.mono (by norm_num))) h.right (gaussianOmega_pos 8)
    (cap10_zgap h.offset) (neg_le_neg (log_le_log (gaussianPhi_pos _)
      (gaussianPhi_strict.monotone he))) t

end Selection
