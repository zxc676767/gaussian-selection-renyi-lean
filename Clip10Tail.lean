import Clip10Diff
import Clip10IBP

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_test (a b : ℝ) :
    0 ≤ clip10V a - (2*b)*clip10U a + b^2*gaussianPhi (-a) := by
  let f (n : ℕ) (t : ℝ) := gaussianPDFReal 0 1 t*(t-a)^n
  have hi (n : ℕ) : Integrable (f n) (volume.restrict (Ioi a)) := (clip10_raw_int a n).integrableOn
  have hp : 0 ≤ ∫ t in Ioi a, f 2 t - 2*b*f 1 t + b^2*f 0 t := by
    apply integral_nonneg
    intro t
    unfold f
    exact (mul_nonneg (gaussianPDFReal_nonneg 0 1 t) (sq_nonneg (t-a-b))).trans_eq (by ring)
  rw [integral_add ((hi 2).sub' ((hi 1).const_mul _)) ((hi 0).const_mul _),
    integral_sub (hi 2) ((hi 1).const_mul _),integral_mul_left,integral_mul_left] at hp
  rw [← clip10_raw_two,← clip10_raw_one,← clip10_raw_zero]
  exact hp

theorem clip10_var_nn (a : ℝ) : 0 ≤ clip10Var a := by
  unfold clip10Var
  linarith only [clip10_test a (clip10U a),mul_le_mul_of_nonneg_left
    (gaussianPhi_le_one (-a)) (sq_nonneg (clip10U a))]

theorem clip10_half {a : ℝ} (ha : 0 ≤ a) : 2*(clip10U a)^2 ≤ clip10V a := by
  have hs := gaussianPhi_mono (neg_nonpos.mpr ha)
  have hh : gaussianPhi (-a) ≤ 1/2 := by
    have he := triad_phi_add_neg 0
    rw [neg_zero] at he
    linarith only [hs,he]
  linarith only [clip10_test a (2*clip10U a),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (clip10U a))]

theorem clip10_third_mono : AntitoneOn clip10Third (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr fun t => (clip10_thirdd t).continuousAt).continuousOn
  · exact fun t _ => (clip10_thirdd t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(clip10_thirdd t).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num) (gaussianPhi_pos _)).le
    (sub_nonpos.mpr (clip10_half (mem_Ici.mp (interior_subset ht))))

end Selection
