import Seed18Near

/-! A binary face perturbed by a third, exponentially small, atom. -/
noncomputable section
open Real Set
namespace Selection

def seed18P (i : Fin 3) : ℝ := if i = 0 then 2/3 else if i = 1 then 1/3 else 0

def seed18Q (u : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 2/3 + (u/8)*exp (-u)
  else if i = 1 then 1/3 - (u/8+1)*exp (-u) else exp (-u)

theorem seed18_law : Law seed18P := by
  constructor
  · intro i
    unfold seed18P
    split_ifs <;> norm_num
  rw [Fin.sum_univ_three]
  change (2:ℝ)/3+1/3+0 = 1
  norm_num

theorem seed18_size : (positiveSupport seed18P).card = 2 := by
  have he : positiveSupport seed18P = {0,1} := by
    ext i
    rw [mem_positiveSupport]
    simp only [Finset.mem_insert,Finset.mem_singleton,seed18P]
    split_ifs <;> simp_all
  rw [he]
  decide

variable {u : ℝ}

theorem seed18_small (hu : 16 ≤ u) : (u/8+1)*exp (-u) < 1/12 := by
  rw [exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  have h := add_one_le_exp (u/2)
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ u/2+1) h 2
  rw [pow_two (exp _),←exp_add,add_halves] at hh
  nlinarith only [hu,hh,sq_nonneg (u-16)]

theorem seed18_lawQ (hu : 16 ≤ u) : Law (seed18Q u) := by
  have h := seed18_small hu
  have hp : 0 < u := by linarith
  have hq : 0 ≤ u/8*exp (-u) := by positivity
  constructor
  · intro i
    unfold seed18Q
    split_ifs <;> linarith only [hq,h,exp_pos (-u)]
  rw [Fin.sum_univ_three]
  change 2/3+(u/8)*exp (-u)+(1/3-(u/8+1)*exp (-u))+exp (-u)=1
  ring

theorem seed18_log_bound {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x*log x - a*log a ≤ (x-a)*(1+log x) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx ha)) ha.le
  rw [log_div hx.ne' ha.ne',mul_sub a (x/a),mul_div_cancel₀ _ ha.ne'] at h
  linarith

theorem seed18_gain (hu : 16 ≤ u) : seed18Sum (seed18Q u) < seed18Sum seed18P := by
  let s := exp (-u)
  let δ := u/8 * s
  let x := 2/3 + δ
  let y := 1/3 - (u/8+1)*s
  have hs : 0 < s := exp_pos _
  have hδ : 0 < δ := mul_pos (by linarith) hs
  have hy : 1/4 < y := by
    unfold y s
    linarith only [seed18_small hu]
  have hxy : y = 1/3 - (δ+s) := by unfold y δ; ring
  have hx : 0 < x := by unfold x; linarith
  have hxl : log x ≤ 0 := log_nonpos hx.le (by unfold x; linarith)
  have hyl : -2 < log y := by
    apply (lt_log_iff_exp_lt (lt_trans (by norm_num : (0:ℝ) < 1/4) hy)).mpr
    apply lt_trans _ hy
    rw [exp_neg,inv_lt_comm₀ (exp_pos _) (by norm_num),show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_gt_d9]
  have he : x*log x - (2/3)*log (2/3) ≤ δ := by
    apply (seed18_log_bound hx (by norm_num)).trans
    rw [show x-2/3 = δ by unfold x; ring]
    exact (show δ*(1+log x) ≤ δ by linarith only [mul_nonpos_of_nonneg_of_nonpos hδ.le hxl])
  have hf : y*log y - (1/3)*log (1/3) ≤ δ+s := by
    apply (seed18_log_bound (lt_trans (by norm_num : (0:ℝ) < 1/4) hy) (by norm_num)).trans
    rw [show y-1/3 = -(δ+s) by linarith]
    linarith only [mul_pos (add_pos hδ hs) (show 0 < 2+log y by linarith only [hyl])]
  have hg : 2*δ+s < u*s := by
    unfold δ
    nlinarith only [mul_le_mul_of_nonneg_right hu hs.le,hs]
  have hl : log s = -u := log_exp _
  unfold seed18Sum
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change x*log x+y*log y+s*log s < (2/3)*log (2/3)+(1/3)*log (1/3)+0*log 0
  rw [hl]
  linarith only [he,hf,hg]

end Selection
