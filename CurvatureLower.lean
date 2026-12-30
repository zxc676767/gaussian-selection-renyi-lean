import ScoreCenter
import ShiftCompare
import ScoreHigher

/-! A strict derivative bound from two different tests of the
likelihood ratio on the left of its crossing. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem centerKernel_gain (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    ∃ b L : ℝ, 0 < L ∧ ∀ y, x < y →
      L * (omegaRatio x (b-1) y - omegaRatio x b y) ≤
        (gaussianM p v y - gaussianM p v x)*gaussianJ p v (-y) := by
  obtain ⟨b,hb⟩ := reverse_root hp v _ (gaussianM_pos hp v x)
  have ht (t : ℝ) : 0 < gaussianK p v t * gaussianOmega (t + x) := by
    simpa using gaussianJ_kernel_pos p v (-x) t
  have hz : (∫ t, centerKernel p v x x t) = 0 := by
    rw [(centerKernel_integral hp v x x).2, sub_self, zero_mul]
  have hs (t : ℝ) (h : t < b) : 0 < centerKernel p v x x t :=
    mul_pos (ht t) (sub_pos.mpr (hb.symm.trans_lt (reverse_strict hp v h)))
  have hn (t : ℝ) (h : b ≤ t) : centerKernel p v x x t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ht t).le
      (sub_nonpos.mpr (((reverse_strict hp v).antitone h).trans_eq hb))
  obtain ⟨L,hL,hg⟩ := shift_compare (F := centerKernel p v x) (R := omegaRatio x)
    (fun y => (centerKernel_integral hp v x y).1) hz hs hn (centerKernel_shift p v x)
    (fun _ h => omegaRatio_anti h)
  exact ⟨b,L,hL,fun y hy => (hg y hy).trans_eq (centerKernel_integral hp v x y).2⟩

theorem gaussianM_deriv_pos (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    0 < deriv (gaussianM p v) x := by
  obtain ⟨b,L,hL,hg⟩ := centerKernel_gain hp v x
  have hJ := (gaussianJ_differentiable hp v (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  have hM := ((gaussianM_smooth hp v).1 x).hasDerivAt
  have hd := (((hM.sub_const (gaussianM p v x)).mul hJ).sub
    (((omegaRatio_deriv x (b-1)).sub (omegaRatio_deriv x b)).const_mul L))
  have hn : 0 ≤ deriv (gaussianM p v) x * gaussianJ p v (-x) -
      L * (-millsL (b-1+x) - -millsL (b+x)) := by
    have ht := hd.tendsto_slope_zero_right
    simp only [Function.comp_def, omegaRatio_base, sub_self, mul_zero, zero_mul,
      sub_zero, add_zero, smul_eq_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht₀ : 0 < t := ht'
    exact mul_nonneg (inv_nonneg.mpr ht₀.le) (sub_nonneg.mpr (hg _ (by linarith)))
  have ha := mul_pos hL (sub_pos.mpr (neg_lt_neg
    (millsL_strict (show b-1+x < b+x by linarith))))
  exact pos_of_mul_pos_left (ha.trans_le (sub_nonneg.mp hn)) (gaussianJ_pos hp v _).le

end Selection
