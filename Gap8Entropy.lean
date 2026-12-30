import Gap8Five
import LocalCutMultiplicity
import LongEstimate

/-! Entropy thresholds for two and three distinct masses, with no
dimension cap and no optimization over a contact position. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {α h r : ℝ}

theorem gap8_mass_from_score (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hm : gaussianM p v 0 < r) :
    -1 + log (normalLoss r) < log (gaussianJ p v 0) := by
  have he := long_reverse_bound hp v 0
  rw [sub_zero] at he
  have h1 := (reverse_strict hp v hm).trans_le he
  have hK : -log (gaussianK p v r) < 1 := by
    refine (long_cost_product hv r).trans_lt ?_
    have h2 : 0 < hazardScale r := div_pos (normalLoss_pos _) (gaussianOmega_pos _)
    refine (mul_lt_mul_of_pos_left (h1.trans hm) h2).trans ?_
    rw [hazardScale,div_mul_eq_mul_div,div_lt_iff₀ (gaussianOmega_pos _),one_mul]
    have hl : r ≤ millsL r := le_add_of_nonneg_right (gaussianOmega_pos _).le
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hl (normalLoss_pos _).le).trans_lt (mills_loss_strict r)
  have hcut := long_cut hp v 0 r
  rw [add_zero,neg_zero] at hcut
  have hl := log_le_log (mul_pos (long_K_pos p v r) (normalLoss_pos r)) hcut
  rw [log_mul (long_K_pos _ _ _).ne' (normalLoss_pos _).ne'] at hl
  linarith only [hK,hl]

theorem PriceSolution.gap8_entropy_score (hs : PriceSolution α h p v) (ha : 1 < α)
    (hh : α*(1-log (normalLoss r)) ≤ (α-1)*h) :
    r ≤ gaussianM p v 0 := by
  by_contra! hm
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hJ := gap8_mass_from_score hs.law (fun i hi => (hv i hi).1) hm
  obtain ⟨i,hi,he⟩ := hs.top
  have hP := hs.mass i hi
  rw [he] at hP
  rw [← hP] at hJ
  have hsum : (p i)^α ≤ ∑ j, (p j)^α :=
    Finset.single_le_sum (f := fun j => (p j)^α)
      (fun j _ => rpow_nonneg (hs.law.1 j) _) (Finset.mem_univ i)
  have hl := log_le_log (rpow_pos_of_pos hi α) hsum
  rw [log_rpow hi] at hl
  have hlev := hs.level
  rw [entropy,div_eq_iff (sub_ne_zero.mpr ha.ne)] at hlev
  linarith only [hlev,hl,hh,mul_lt_mul_of_pos_left hJ (zero_lt_one.trans ha)]

theorem PriceSolution.gap8_entropy_two (hs : PriceSolution α h p v) (ha : 1 < α)
    (hh : α*(1-log (normalLoss (√(1/(α-1))))) ≤ (α-1)*h) :
    (positiveMasses p).card ≤ 2 := by
  have hb := sub_pos.mpr ha
  have hr := hs.gap8_entropy_score ha hh
  obtain ⟨_,_,_,hv⟩ := hs.price
  apply hs.two_of_unequal_secants ha
  intro i j k hk hkj hji _ _
  have hc := hs.triple_score_cut ha hk hkj hji
  have h0 : 0 ≤ -v i := neg_nonneg.mpr (hv i ((hk.trans hkj).trans hji)).1
  have hs' := hr.trans ((gaussianM_increasing hs.law v).monotone h0)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hs' 2) hb.le
  rw [sq_sqrt (by positivity),show (α-1)*(1/(α-1))=1 by field_simp] at hq
  exact (not_lt_of_ge hq) (hc.trans_le (sub_le_self _ (by positivity)))

theorem PriceSolution.gap8_entropy_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hh : α*(1-log (normalLoss 5)) ≤ (α-1)*h) :
    (positiveMasses p).card ≤ 3 := by
  by_contra! hb
  obtain ⟨t,ht,_,hm,_⟩ := hs.gap8_five_compact ha hb
  exact not_lt_of_ge ((hs.gap8_entropy_score ha hh).trans (gaussianM_increasing hs.law v ht).le) hm

theorem gaussian_gap8_entropy_two [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h)
    (hh : α*(1-log (normalLoss (√(1/(α-1))))) ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  rcases hm with hm|hm
  · obtain ⟨v,hs⟩ := min_solution ha hp he hm
    exact hs.gap8_entropy_two ha hh
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh0
  · exact (near_entropy_endpoint ha hp he (Or.inl h0.symm)).trans (by decide)
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact (near_entropy_endpoint ha hp he (Or.inr hu)).trans (by decide)
  obtain ⟨v,hs,_⟩ := max_solution ha hh0 hu hp he hm
  exact hs.gap8_entropy_two ha hh

theorem gap8_threshold_bound {m : ℝ} (hp : 0 < m) :
    1-log (normalLoss m) ≤ 2+m^2/2+log (m+1) := by
  have h₁ : gaussianPhi (-m) ≤ normalLoss m := by
    unfold normalLoss
    linarith [log_le_sub_one_of_pos (gaussianPhi_pos m), triad_phi_add_neg m]
  have h₂ : gaussianOmega (-m) ≤ m+1 := by
    have h := millsL_strict (neg_neg_of_pos hp)
    unfold millsL at h
    linarith only [h,strong_omega_zero.2]
  have he := gaussianPhi_mul_omega (-m)
  rw [SharpGap.pdf_eq,SharpGap.ga,SharpGap.wo,neg_sq] at he
  have hs : 0 < √(2*π) := by positivity
  have he' := congrArg Real.log he
  rw [log_mul (gaussianPhi_pos _).ne' (gaussianOmega_pos _).ne',
    log_mul (inv_ne_zero hs.ne') (exp_pos _).ne',log_inv,log_exp] at he'
  have hb : log (√(2*π)) ≤ 1 := (log_le_iff_le_exp hs).mpr
    (by linarith [long_sqrt_bound,exp_one_gt_d9])
  linarith only [he',hb,log_le_log (gaussianOmega_pos _) h₂,log_le_log (gaussianPhi_pos _) h₁]

theorem gap8_threshold_five : 1-log (normalLoss 5) ≤ 16.5 := by
  have he : log (5+1) ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 5+1)).mpr
    rw [show exp 2 = exp 1 ^ 2 by rw [← exp_nat_mul];norm_num]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 2]
  apply (gap8_threshold_bound (show (0:ℝ) < 5 by norm_num)).trans
  exact (add_le_add (le_refl _) he).trans (by norm_num)

theorem gaussian_gap8_elementary_two [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h)
    (hh : α*(2+1/(α-1)/2+log (√(1/(α-1))+1)) ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  have hb := sub_pos.mpr ha
  have ht := gap8_threshold_bound (show 0 < √(1/(α-1)) by positivity)
  rw [sq_sqrt (by positivity)] at ht
  exact gaussian_gap8_entropy_two ha hp he
    ((mul_le_mul_of_nonneg_left ht (zero_lt_one.trans ha).le).trans hh) hm

end Selection
