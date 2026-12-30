import Cap10Mass
import Cap10Bound

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem Cap10Law.left {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) :
    1/6 ≤ p 6 := by
  have hd := cap10_density_int h.offset h.mono h.nn h.bdd
  have hi := cap10_int h.offset h.mono h.nn h.bdd pg9_L
  have hl : (∫ t, osc9Density x p t * 6 - osc9Density x p t*millsL t) ≤
      ∫ t, gaussianPDFReal 0 1 t * (p 6*6) := by
    apply integral_mono ((hd.mul_const 6).sub hi) ((integrable_gaussianPDFReal 0 1).mul_const _)
    intro t
    have hz := cap10_nn x h.nn t
    have hn := gaussianPDFReal_nonneg 0 1 t
    rcases le_total t 6 with ht|ht
    · have hw := (pg9_kernel h.offset (p := fun _ => p 6) (fun _ => h.nn 6)
        (fun _ => le_rfl) t).2
      have he : osc9Density x p t ≤ gaussianPDFReal 0 1 t * p 6 :=
        (mul_le_mul_of_nonneg_left (h.mono ht)
          (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le).trans hw
      exact (sub_le_self _ (mul_nonneg hz (millsL_pos t).le)).trans
        ((mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 6)).trans_eq (mul_assoc _ _ _))
    have hh : 6 ≤ millsL t := ht.trans (le_add_of_nonneg_right (gaussianOmega_pos _).le)
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hh hz)).trans
      (mul_nonneg hn (mul_nonneg (h.nn _) (by norm_num)))
  rw [integral_sub (hd.mul_const 6) hi,integral_mul_right,integral_mul_right,h.mass,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hl
  have hc := h.cap
  unfold cap10M cap10Int at hc
  linarith only [hl,hc]

end Selection
