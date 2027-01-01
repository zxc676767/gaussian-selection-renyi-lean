import Triad12Rate
import Anchor11Final

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n} {s x y : ℝ}

abbrev Triad12Full := Triad12Span (9000/10^4) (33379/10^4)

/-- An order-free curvature bound for an arbitrary anchored product. -/
theorem triad12_curve (hw : Triad12Full) (hu : Law u)
    (ht : ∃ i, 0 < u i ∧ c i = 0) (hv : ∀ i, 0 < u i → c i ≤ 0)
    (hs : 0 ≤ s) (hb : gaussianM u c s ≤ 3.3379) :
    0.27*gaussianM u c s-0.04*(gaussianM u c s)^2 ≤ deriv (gaussianM u c) s := by
  obtain ⟨t,hst,_,he,hd⟩ := near_match_one hu hv ht s
  have hm := triad11_global_M hu ht hs
  have h : triad12M t = gaussianM u c s := he
  have hI : triad12M t ∈ Icc (9000/10^4:ℝ) (33379/10^4) := by
    rw [h]
    constructor <;> linarith only [hb,hm]
  have h0 := hw t (hs.trans hst) hI
  rw [h] at h0
  exact h0.trans hd

theorem triad12_seven : (1000:ℝ) < exp 7 := by
  rw [show (7:ℝ) = (↑(7:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7)

theorem triad12_steady (hu : Law u)
    (hc : ∀ t ∈ Icc 0 s, deriv (gaussianM u c) t < 1-1/3)
    (hs : 0 ≤ s) :
    (gaussianM u c s)^2 ≤ (gaussianM u c 0)^2+4/3*logGap (gaussianJ u c) s := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  let F := fun t => M t^2-4/3*K t
  let D := fun t => 2*M t*deriv M t-4/3*M t
  have h0 : K 0 = 0 := logGap_zero _ (gaussianJ_pos hu c 0)
  change M s^2 ≤ M 0^2+4/3*K s
  rcases hs.eq_or_lt with e|h
  · rw [← e,h0,mul_zero,add_zero]
  have hd (t) : HasDerivAt F (D t) t := by
    convert (((gaussianM_smooth hu c).1 t).hasDerivAt.pow 2).sub
      ((gaussianLogGap_deriv hu c t).const_mul (4/3)) using 1
    simp [D,M]
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope F D h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hl : D v ≤ 0 := by
    unfold D M
    linarith only [mul_le_mul_of_nonneg_left (hc v (Ioo_subset_Icc_self hv)).le
      (gaussianM_pos hu c v).le]
  rw [he,sub_zero,div_le_iff₀ h,zero_mul] at hl
  unfold F at hl
  linarith only [hl,h0]

theorem PriceSolution.triad12_window (hs : PriceSolution α h u c) (hw : Triad12Full)
    (hi : 0 < u i) (hj : 0 < u j) (hne : i ≠ j) (htop : c i = 0)
    (hn : (positiveSupport u).card = 3) (hbot : c j = -(x+y)) (hjl : 0.001 < u j) :
    ∀ s ∈ Icc 0 (x+y), 0.27*gaussianM u c s-0.04*(gaussianM u c s)^2 ≤
      deriv (gaussianM u c) s := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  have h0 : gaussianM u c 0 ≤ 1.28 := by
    refine (triad_score_cap_exact hs.law hn (v := c) (fun l hl => (hv l hl).1)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    linarith only [h]
  have hP : u i = gaussianJ u c 0 := by rw [← htop];exact hs.mass i hi
  have hL : logGap (gaussianJ u c) (x+y) ≤ 7 := by
    rw [logGap,← hP,← hbot,← hs.mass j hj]
    apply (log_le_iff_le_exp (div_pos hi hj)).mpr
    apply le_trans _ triad12_seven.le
    rw [div_le_iff₀ hj]
    linarith only [hjl,law_le_one hs.law i]
  have hC := profile_fisher_cap hs.law (mem_positiveSupport.mpr hi)
    (mem_positiveSupport.mpr hj) hne hbot
  rw [hn,Nat.cast_ofNat] at hC
  intro s ht
  apply triad12_curve hw hs.law hs.top (fun l hl => (hv l hl).1) ht.1
  have hS := triad12_steady hs.law (fun t hu => hC t ⟨hu.1,hu.2.trans ht.2⟩) ht.1
  have hK := (backMap_strict hs.law c).monotone ht.2
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [hS,hK,hL,pow_le_pow_left₀ (gaussianM_pos hs.law c 0).le h0 2]

end Selection
