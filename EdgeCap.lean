import EdgeActual
import CompactFinish

/-! A short first interval bounds the number of labels, which in turn
limits score growth all the way to the far endpoint. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {i j : Fin n} {x y : ℝ}

theorem edge_lipschitz (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j) (hc2 : c j = -(x+y))
    (hx : 0 < x) (hy : 0 < y) :
    gaussianM u c (x+y) ≤ gaussianM u c 0 +
      (1-1/((positiveSupport u).card : ℝ))*(x+y) := by
  have hd := (gaussianM_smooth hu c).1
  have hxy := add_pos hx hy
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope (gaussianM u c) hxy
    hd.continuous.continuousOn hd.differentiableOn
  have h := profile_fisher_cap hu hi hj hne hc2 s (Ioo_subset_Icc_self hs)
  rw [he,sub_zero,div_lt_iff₀ hxy] at h
  linarith only [h]

theorem edge_cap (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j) (hc0 : c i = 0)
    (hc2 : c j = -(x+y)) (hm : ∀ k ∈ middleLabels (positiveSupport u) i j, c k = -x)
    (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 0.11) (hy' : y ≤ 4.041)
    (hu' : gaussianM u c 0 ≤ 1.25) (hv : 5 ≤ gaussianM u c (x+y)) : False := by
  have hscore : gaussianM u c (-(-x)) ≤ 1.4 := by
    rw [neg_neg]
    have h : gaussianM u c x - x < gaussianM u c 0 - 0 := gaussianM_difference hu c hx
    linarith only [h,hu',hx']
  have hcount := compact_label_bound (a := -x) hu hscore
    (Finset.erase_subset j (positiveSupport u)) (by
      intro k hk
      obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
      by_cases hki : k = i
      · rw [hki,hc0]
        exact neg_nonpos.mpr hx.le
      exact (hm k (Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr ⟨hki,hk'⟩⟩)).ge)
  have hs : √(2*π) ≤ (2.51:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  have he : exp ((1.4:ℝ)^2/2) ≤ 2.72 :=
    (exp_le_exp.mpr (by norm_num : (1.4:ℝ)^2/2 ≤ 1)).trans (by linarith [exp_one_lt_d9])
  have hlt : (((positiveSupport u).erase j).card : ℝ) < 10 :=
    hcount.trans_lt ((mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1.4))
      he (exp_pos _).le (by norm_num)).trans_lt (by norm_num))
  have hl : ((positiveSupport u).erase j).card < 10 := by exact_mod_cast hlt
  have hN : ((positiveSupport u).card : ℝ) ≤ 10 := by
    exact_mod_cast (show (positiveSupport u).card ≤ 10 by
      have h := Finset.card_erase_add_one hj
      omega)
  have hpos : (0:ℝ) < (positiveSupport u).card := by exact_mod_cast support_pos hu
  have hc : 1-1/((positiveSupport u).card : ℝ) ≤ 0.9 := by
    have hh : (0.1:ℝ) ≤ 1/((positiveSupport u).card : ℝ) :=
      (le_div_iff₀ hpos).mpr (by linarith only [hN])
    linarith only [hh]
  linarith only [hv,edge_lipschitz hu hi hj hne hc2 hx hy,hu',hx',hy',
    mul_le_mul_of_nonneg_right hc (add_pos hx hy).le]

end Selection
