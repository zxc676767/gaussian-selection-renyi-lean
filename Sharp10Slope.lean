import Sharp9Center

/-! Lipschitz control of the fourth derivative kernel, with a
quadratic integrable envelope. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10G (x : ℝ) := gaussianOmega x * reg8R x

theorem sharp10G_eq (x : ℝ) :
    sharp10G x = (millsL x + gaussianOmega x)*deriv (deriv gaussianOmega) x -
      2*millsV x*(1-millsV x) := by
  have ht := gaussianOmega_third x
  have h : deriv (deriv (deriv gaussianOmega)) x = -sharp10G x := by
    rw [show deriv (deriv gaussianOmega) = fun y => gaussianOmega y*millsQ y from
      funext fun t => (gaussianOmega_second t).deriv]
    exact (reg8R_deriv x).deriv
  rw [ht.deriv] at h
  linarith only [h]

theorem sharp10G_deriv (x : ℝ) :
    HasDerivAt sharp10G
      (3*(2*millsV x-1)*deriv (deriv gaussianOmega) x -
        (millsL x+gaussianOmega x)*sharp10G x) x := by
  have hv : HasDerivAt millsV (deriv (deriv gaussianOmega) x) x := by
    rw [(gaussianOmega_second x).deriv]
    exact millsV_deriv x
  have hw : HasDerivAt gaussianOmega (millsV x-1) x := by
    convert gaussianOmega_deriv x using 1
    unfold millsV millsL
    ring
  have hd : HasDerivAt (deriv (deriv gaussianOmega)) (-sharp10G x) x := by
    rw [sharp10G_eq]
    convert gaussianOmega_third x using 1
    ring
  conv => arg 1; rw [funext sharp10G_eq]
  convert (((millsL_deriv x).add hw).mul hd).sub
    ((hv.const_mul 2).mul (hv.const_sub 1)) using 1
  ring

theorem sharp10_sum (x : ℝ) : millsL x + gaussianOmega x ≤ |x| + 2 := by
  have h0 : gaussianOmega 0 ≤ 1 := by nlinarith only [short_omega_zero.2]
  rcases le_total 0 x with h|h
  · have hw := gaussianOmega_strictAnti.antitone h
    unfold millsL
    rw [abs_of_nonneg h]
    linarith only [hw,h0]
  have hw := gaussianOmega_affine_bound x
  unfold millsL
  rw [abs_of_nonpos h] at hw ⊢
  linarith only [hw,h0]

theorem sharp10G_size (x : ℝ) : |sharp10G x| ≤ (|x|+2)/3 := by
  have ha := add_pos (millsL_pos x) (gaussianOmega_pos x)
  have hv := millsV_pos x
  have hw := millsV_lt_one x
  rw [sharp10G_eq,abs_le]
  constructor
  · linarith only [mul_pos ha (gaussianOmega_second_pos x),
      sq_nonneg (2*millsV x-1),abs_nonneg x]
  linarith only [mul_le_mul_of_nonneg_left (gaussianOmega_second_lt_third x).le ha.le,
    mul_pos hv (sub_pos.mpr hw),sharp10_sum x]

theorem sharp10G_bound (x : ℝ) :
    |deriv sharp10G x| ≤ 1 + (|x|+2)^2/3 := by
  have h1 : |2*millsV x-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [millsV_pos x,millsV_lt_one x]
  rw [(sharp10G_deriv x).deriv]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (gaussianOmega_second_pos x),
    abs_of_pos (add_pos (millsL_pos x) (gaussianOmega_pos x))]
  apply add_le_add
  · linarith only [mul_le_mul h1 (gaussianOmega_second_lt_third x).le
      (gaussianOmega_second_pos x).le (by norm_num)]
  linarith only [mul_le_mul (sharp10_sum x) (sharp10G_size x) (abs_nonneg _) (by positivity)]

theorem sharp10G_move {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    |sharp10G (x-y) - sharp10G x| ≤ (6+x^2)*|y| := by
  have h (t : ℝ) (ht : |t-x| ≤ 1) : |deriv sharp10G t| ≤ 6+x^2 := by
    have hu : |t|+2 ≤ |x|+3 := by
      have hm := abs_add_le (t-x) x
      rw [sub_add_cancel] at hm
      linarith only [hm,ht]
    apply (sharp10G_bound t).trans
    linarith only [mul_le_mul hu hu (by positivity) (by positivity),
      sq_nonneg (2*|x|-3),sq_abs x]
  have hd (t) := (sharp10G_deriv t).differentiableAt.hasDerivAt
  rcases lt_trichotomy 0 y with hp|rfl|hp
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sharp10G (deriv sharp10G)
      (sub_lt_self x hp) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hm := h t (abs_le.mpr ⟨by linarith only [ht.1,le_abs_self y,hy],by linarith only [ht.2]⟩)
    rw [he,abs_div,sub_sub_cancel] at hm
    rw [abs_sub_comm]
    exact (div_le_iff₀ (abs_pos.mpr hp.ne')).mp hm
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sharp10G (deriv sharp10G)
    (by linarith only [hp] : x < x-y) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => hd t)
  have hm := h t (abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2,neg_le_abs y,hy]⟩)
  rw [he,abs_div,show x-y-x = -y by ring,abs_neg] at hm
  exact (div_le_iff₀ (abs_pos.mpr hp.ne)).mp hm

end Selection
