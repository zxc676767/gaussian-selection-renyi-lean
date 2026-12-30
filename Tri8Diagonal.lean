import TriadScore
import ShortBound

/-! An explicit one-sided Taylor bound extracted from the three
exact moments on the diagonal. -/
noncomputable section
open Real Set
namespace Selection

def tri8Ref := gaussianJ triadLaw 0
def tri8A := 3/(4*√π)
def tri8B := 9/(4*π*√3)

theorem tri8_constants :
    0 < tri8A ∧ tri8A ≤ 0.43 ∧ 0.178 ≤ tri8A^2 ∧
      0.4 ≤ tri8B ∧ tri8B ≤ 0.42 ∧ (1/3)*tri8B = (2-triadOrder)*tri8A^2 := by
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hl : 1.77 < √π := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [pi_gt_d4]
  have hl' : (1.73:ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)];norm_num
  have hu' : √3 < (1.74:ℝ) := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  unfold tri8A tri8B
  refine ⟨by positivity,?_,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl]
  · rw [div_pow,mul_pow,sq_sqrt pi_pos.le,le_div_iff₀ (by positivity)]
    linarith only [pi_lt_d4]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul pi_lt_d4.le hu'.le (by positivity) (by norm_num)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul pi_gt_d4.le hl'.le (by norm_num) pi_pos.le]
  linarith only [triad_identity triadOrder]

theorem tri8_ref_bounds {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (he' : e ≤ 0.14) :
    1/3-tri8A*d ≤ tri8Ref (-d) ∧
    deriv tri8Ref e ≤ tri8A+0.47*e ∧
    tri8B-d/3 ≤ deriv (deriv tri8Ref) (-d) := by
  have h0 : tri8Ref 0 = 1/3 := triad_score_origin (fun _ => by norm_num [triadLaw])
  have h1 : deriv tri8Ref 0 = tri8A := triadJ_first.deriv
  have h2 : deriv (deriv tri8Ref) 0 = tri8B := triadJ_second.deriv
  have hj : Differentiable ℝ tri8Ref := gaussianJ_differentiable triadLaw_prob 0
  have hk : Differentiable ℝ (deriv tri8Ref) := gaussianJ_twice triadLaw_prob 0
  have hs : Differentiable ℝ (deriv (deriv tri8Ref)) := gaussianJ_thrice triadLaw_prob 0
  have hinc : StrictMono (deriv tri8Ref) :=
    strictMono_of_deriv_pos (gaussianJ_second_pos triadLaw_prob 0)
  have hd' (t : ℝ) : HasDerivAt (fun z => deriv (deriv tri8Ref) z - z/3)
      (deriv (deriv (deriv tri8Ref)) t - 1/3) t :=
    (hs t).hasDerivAt.sub ((hasDerivAt_id' t).div_const 3)
  have hdec : StrictAnti (fun z => deriv (deriv tri8Ref) z - z/3) := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hd' t).deriv]
    exact sub_neg.mpr (gaussianJ_third_lt_third triadLaw_prob 0 t)
  refine ⟨?_,?_,?_⟩
  · rcases hd.eq_or_lt with h|h
    · rw [← h,neg_zero,h0];norm_num
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope tri8Ref (deriv tri8Ref)
      (neg_neg_of_pos h) (fun z _ => (hj z).continuousAt.continuousWithinAt)
      (fun z _ => (hj z).hasDerivAt)
    rw [zero_sub,neg_neg,h0] at ht'
    linarith only [(div_le_iff₀ h).mp (ht'.symm.trans_le
      ((hinc ht.2).le.trans_eq h1))]
  · rcases he.eq_or_lt with h|h
    · rw [← h,h1];norm_num
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (deriv tri8Ref) (deriv (deriv tri8Ref))
      h (fun z _ => (hk z).continuousAt.continuousWithinAt) (fun z _ => (hk z).hasDerivAt)
    have hb := hdec ht.1
    rw [sub_zero,h1] at ht'
    have hle : deriv (deriv tri8Ref) t ≤ 0.47 := by
      change deriv (deriv tri8Ref) t-t/3 < deriv (deriv tri8Ref) 0-0/3 at hb
      linarith only [hb,h2,ht.2,he',tri8_constants.2.2.2.2.1]
    linarith only [(div_le_iff₀ h).mp (ht'.symm.trans_le hle)]
  have hlo : deriv (deriv tri8Ref) 0 - 0/3 ≤ deriv (deriv tri8Ref) (-d)-(-d)/3 :=
    hdec.antitone (neg_nonpos.mpr hd)
  linarith only [hlo,h2]

theorem tri8_sign {α d e J S Q : ℝ} (ha : triadOrder < α) (ha' : α ≤ 3/2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hgap : 2*(d+e) ≤ α-triadOrder)
    (hJ : tri8Ref (-d) ≤ J) (hS : S ≤ deriv tri8Ref e)
    (hQ : deriv (deriv tri8Ref) (-d) ≤ Q) (hs : 0 < S) (hq : 0 < Q) :
    0 < (α-1-1)*S^2+J*Q := by
  obtain ⟨ha0,hac,hac2,hb0,hbc,heq⟩ := tri8_constants
  have hd' : d ≤ 0.14 := by linarith only [ha',hgap,he,triad_interval.1]
  have he' : e ≤ 0.14 := by linarith only [ha',hgap,hd,triad_interval.1]
  obtain ⟨h1,h2,h3⟩ := tri8_ref_bounds hd he he'
  have h4 : 0 ≤ 1/3-tri8A*d := by
    linarith only [mul_le_mul hac hd' hd (by norm_num)]
  have h5 : (1/3)*tri8B-0.3*d ≤ J*Q := by
    have hmul := mul_le_mul_of_nonneg_right (h1.trans hJ) hq.le
    have hmul' := mul_le_mul_of_nonneg_left (h3.trans hQ) h4
    linarith only [hmul,hmul',mul_nonneg ha0.le (sq_nonneg d),
      mul_le_mul_of_nonneg_right (mul_le_mul hac hbc (by linarith only [hb0])
        (by norm_num)) hd,hd]
  have h6 : S^2 ≤ tri8A^2+0.44*e := by
    linarith only [pow_le_pow_left₀ hs.le (hS.trans h2) 2,mul_le_mul_of_nonneg_right hac he,
      mul_le_mul_of_nonneg_right he' he,he]
  have h7 : (2-α)*S^2 ≤ (2-α)*tri8A^2+0.34*e := by
    linarith only [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2-α by linarith only [ha']),
      mul_le_mul_of_nonneg_right (show 2-α ≤ 0.77 by linarith only [triad_interval.1,ha]) he,he]
  linarith only [heq,h5,h7,hgap,hd,he,ha,mul_le_mul_of_nonneg_right hac2 (sub_pos.mpr ha).le]

end Selection
