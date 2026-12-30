import LongRatio
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! Stability of the first-order equation satisfied by 1/omega.
All tolerances in this file are exact rational numbers. -/
noncomputable section
open Real Set
namespace Selection

def gridInit : ℝ := 125331413731550025 / 100000000000000000
def gridInv (x : ℝ) := (gaussianOmega x)⁻¹

theorem gridInv_deriv (x : ℝ) : HasDerivAt gridInv (1+x*gridInv x) x := by
  have h := (gaussianOmega_pos x).ne'
  convert (gaussianOmega_deriv x).inv h using 1
  rw [gridInv]
  field_simp
  ring

theorem gridInit_error : |gridInv 0 - gridInit| ≤ 1 / 10^16 := by
  rw [gridInv,long_omega_zero,inv_div,gridInit,abs_le]
  have hl : 2.5066282746310004 ≤ √(2*π) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d20])
  have hu : √(2*π) ≤ 2.5066282746310006 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_d20]⟩
  constructor <;> linarith

theorem grid_exp8 {x : ℝ} (hx : |x| ≤ 4) : exp (x^2/2) ≤ 10000 := by
  have hu := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hu
  apply le_trans (exp_le_exp.mpr (show x^2/2 ≤ (8:ℕ) * (1:ℝ) by norm_num;linarith))
  rw [exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 8).trans
    (by norm_num)

theorem grid_mvt {F : ℝ → ℝ} {x : ℝ} (hx : |x| ≤ 4)
    (h : ∀ t, |t| ≤ 4 → ∃ d : ℝ, HasDerivAt F d t ∧ |d| ≤ 1/10^17) :
    |F x - F 0| ≤ 4/10^17 := by
  have hL (a b : ℝ) (ha : -4 ≤ a) (hb : b ≤ 4) (hab : a < b) (hlen : b-a ≤ 4) :
      |F b - F a| ≤ 4/10^17 := by
    have hf (t : ℝ) (ht : t ∈ Icc a b) := h t (abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hb⟩)
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab
      (fun t ht => (hf t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (hf t (Ioo_subset_Icc_self ht)).choose_spec.1.differentiableAt.hasDerivAt)
    obtain ⟨d,hd,hb'⟩ := hf t (Ioo_subset_Icc_self ht)
    rw [hd.deriv] at he
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at hb'
    linarith
  rcases lt_trichotomy 0 x with h1|h1|h1
  · exact hL 0 x (by norm_num) (abs_le.mp hx).2 h1 (by linarith [(abs_le.mp hx).2])
  · rw [← h1,sub_self,abs_zero];norm_num
  rw [abs_sub_comm]
  exact hL x 0 (abs_le.mp hx).1 (by norm_num) h1 (by linarith [(abs_le.mp hx).1])

theorem grid_ode_error {P : ℝ → ℝ} (h0 : P 0 = gridInit)
    (hd : ∀ t, |t| ≤ 4 → ∃ z : ℝ, HasDerivAt P (1+t*P t-z) t ∧ |z| ≤ 1/10^17)
    {x : ℝ} (hx : |x| ≤ 4) :
    |gridInv x - P x| ≤ 1 / 10^11 := by
  let F := fun t => (gridInv t-P t)*exp (-(t^2/2))
  have h := grid_mvt (F := F) hx (by
    intro t ht
    obtain ⟨z,hz,hb⟩ := hd t ht
    refine ⟨z * exp (-(t^2/2)), ?_, ?_⟩
    · convert ((gridInv_deriv t).sub hz).mul ((((hasDerivAt_id' t).pow 2).div_const 2).neg.exp) using 1
      norm_num
      ring
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith))).trans hb)
  have hzero : F 0 = gridInv 0 - gridInit := by simp [F,h0]
  rw [hzero] at h
  have hi := abs_sub_le (F x) (gridInv 0-gridInit) 0
  rw [sub_zero,sub_zero] at hi
  have hm : |F x| ≤ 2/10^16 := by linarith only [hi,h,gridInit_error]
  unfold F at hm
  rw [abs_mul,abs_of_pos (exp_pos _),exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hm
  linarith only [hm,grid_exp8 hx]

end Selection
