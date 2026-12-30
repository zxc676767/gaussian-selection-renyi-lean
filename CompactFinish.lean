import CompactSecant
import ShortPower
import LongScore
import ThresholdForms
import PadeExp
import Mathlib.Data.Complex.ExponentialBounds

/-! Counting labels by a common upper bound on the endpoint score.
The constants below use rational inequalities for the exponential. -/
noncomputable section
open Real SharpGap Set
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ}

theorem compact_exp_bound {x : ℝ} {k : ℕ} {u : ℝ}
    (hx : x^2/2 = (k:ℝ) + u) (hu : 0 < num (-u)) :
    exp (x^2/2) ≤ 2.718281829^k * (den (-u) / num (-u)) := by
  rw [hx,exp_add, show exp (k:ℝ) = exp 1 ^ k by rw [← exp_nat_mul,mul_one]]
  have h : exp u ≤ den (-u) / num (-u) := by
    have he := pade_exp (-u)
    rw [exp_neg,← one_div,div_le_div_iff₀ (den_pos _) (exp_pos _)] at he
    rw [le_div_iff₀ hu]
    linarith
  exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) k)
    h (exp_pos _).le (by positivity)

theorem compact_count_top :
    (209:ℝ)/100 * √(2*π)*exp ((209/100)^2/2) < 47 := by
  have hs : √(2*π) ≤ (2.50662828:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  have hu := compact_exp_bound (x := 209/100) (k := 2) (u := 0.18405)
    (by norm_num) (by norm_num [num])
  apply lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 209/100)) hu (exp_pos _).le (by norm_num))
  norm_num [den,num]

theorem compact_count_end :
    (47:ℝ)/10 * √(2*π)*exp ((47/10)^2/2) < 737854 := by
  have hs : √(2*π) ≤ (2.50662828:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  have hu := compact_exp_bound (x := 47/10) (k := 11) (u := 0.045)
    (by norm_num) (by norm_num [num])
  apply lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 47/10)) hu (exp_pos _).le (by norm_num))
  norm_num [den,num]

theorem compact_label_bound (hp : Law p) {a L : ℝ} (hh : gaussianM p v (-a) ≤ L)
    {s : Finset (Fin n)} (hs : s ⊆ positiveSupport p) (hv : ∀ i ∈ s, a ≤ v i) :
    (s.card:ℝ) ≤ L * √(2*π)*exp (L^2/2) := by
  have h := (long_reverse_bound hp v (-a)).trans hh
  have h1 : ∑ _ ∈ s, gaussianOmega L ≤ L := by
    apply le_trans _ h
    unfold gaussianReverseSum
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => (gaussianOmega_pos _).le))
    exact Finset.sum_le_sum fun i hi =>
      gaussianOmega_strictAnti.antitone (by linarith [hv i hi])
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  have h2 : ga * wo L ≤ gaussianOmega L := by
    rw [← pdf_eq,← gaussianPhi_mul_omega]
    exact mul_le_of_le_one_left (gaussianOmega_pos L).le (gaussianPhi_le_one _)
  have h3 := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s.card)).trans h1
  rw [ga,wo,neg_div,exp_neg,← mul_inv,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h3
  rw [mul_assoc]
  exact h3

variable {i j k : Fin n} {α h : ℝ}

theorem compact_power_convex (hp : Law p) {β : ℝ} (hb : 0 < β)
    (hm : 1 ≤ β*(gaussianM p v 0)^2) :
    StrictConvexOn ℝ (Iic 0) (fun x => gaussianJ p v x ^ β) := by
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  have h₂ := gaussianJ_twice hp v
  apply strictConvexOn_of_deriv2_pos (convex_Iic _)
    (fun x _ => ((hJ x).hasDerivAt.rpow_const (Or.inl (hpos x).ne')).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Iic, mem_Iio] at hx
  change 0 < deriv (deriv (fun x => gaussianJ p v x ^ β)) x
  rw [(short_power_second hpos hJ (h₂ x).hasDerivAt β).deriv]
  apply mul_pos (mul_pos hb (rpow_pos_of_pos (hpos x) _))
  have hs := pow_le_pow_left₀ (gaussianM_pos hp v 0).le
    ((gaussianM_increasing hp v (neg_pos.mpr hx)).le) 2
  have hlt := (gaussianM_deriv_lt_one hp v (-x)).trans_le
    (hm.trans (mul_le_mul_of_nonneg_left hs hb.le))
  rw [(gaussianM_hasDerivAt hp h₂ (-x)).deriv, neg_neg] at hlt
  have he : deriv (gaussianJ p v) x = gaussianM p v (-x)*gaussianJ p v x := by
    rw [gaussianM,neg_neg,div_mul_cancel₀ _ (hpos _).ne']
  have hl := (lt_div_iff₀ (hpos x)).mp (sub_lt_comm.mp hlt)
  rw [he]
  linarith only [mul_lt_mul_of_pos_right hl (hpos x)]

theorem PriceSolution.two_of_terminal_score (hs : PriceSolution α h p v) (ha : 123/100 ≤ α)
    (hi : 0 < p i) (hm : 47/10 ≤ gaussianM p v (-v i)) : (positiveMasses p).card ≤ 2 := by
  have hα : 1 < α := by linarith
  apply hs.two_of_unequal_secants hα
  intro a b c hc hcb hba hr
  have hb := hc.trans hcb
  have ha' := hb.trans hba
  have h₁ := hs.ordered hα hb hba
  have h₂ := hs.ordered hα hc hcb
  have hne : a ≠ b := fun e => hba.ne (congrArg p e.symm)
  have hl := hm.trans ((gaussianM_increasing hs.law v).monotone (neg_le_neg (hr i hi).1))
  have h := terminal_secant hs.law ha' hb hne h₁.le h₂.le (h₂.trans h₁) hl
    (β := α-1) (by linarith)
  simp only [divided,if_neg h₁.ne,if_neg h₂.ne,sub_pos] at h
  exact h.ne'

theorem compact_many_labels (hp : Law p) (hN : 737854 ≤ (positiveSupport p).card)
    {a : ℝ} (ha : ∀ i, 0 < p i → a ≤ v i) :
    47/10 < gaussianM p v (-a) := by
  by_contra! h
  have hn : (737854:ℝ) ≤ (positiveSupport p).card := by exact_mod_cast hN
  exact (not_lt_of_ge hn) ((compact_label_bound hp h (Finset.Subset.refl _)
    (fun i hi => ha i (mem_positiveSupport.mp hi))).trans_lt compact_count_end)

theorem compact_many_secant (hp : Law p) (hN : 737854 ≤ (positiveSupport p).card)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (hij : v j ≤ v i) (hkj : v k ≤ v j) (hgap : v k < v i)
    (hmin : ∀ l, 0 < p l → v k ≤ v l) {β : ℝ} (hb : 23/100 ≤ β) :
    let Y := fun t => (gaussianJ p v t)^β
    0 < divided Y (v i) (v j) - divided Y (v j) (v k) :=
  terminal_secant hp hi hj hne hij hkj hgap (compact_many_labels hp hN hmin).le hb

theorem PriceSolution.two_of_many_labels (hs : PriceSolution α h p v)
    (ha : 123/100 ≤ α) (hN : 737854 ≤ (positiveSupport p).card) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (positiveSupport p) v (Finset.card_pos.mp
    (support_pos hs.law))
  exact hs.two_of_terminal_score ha (mem_positiveSupport.mp hi)
    (compact_many_labels hs.law hN (fun l hl => hmin l (mem_positiveSupport.mpr hl))).le

theorem PriceSolution.compact_face (hs : PriceSolution α h p v) (ha : 123/100 ≤ α)
    (h3 : 2 < (positiveMasses p).card) :
    (positiveSupport p).card < 737854 ∧
    ((positiveSupport p).filter (fun i => v i = 0)).card < 47 ∧
    gaussianM p v 0 < 209/100 ∧
    (∀ i, 0 < p i → -(9/2) < v i ∧ v i ≤ 0 ∧ gaussianM p v (-v i) < 47/10) := by
  have h0 : gaussianM p v 0 < 209/100 := by
    by_contra! h
    have hx : 1 ≤ 23/100*(gaussianM p v 0)^2 := by nlinarith
    exact (not_le_of_gt h3) (hs.two_of_power_strictConvex (by norm_num : (0:ℝ)<23/100)
      (by linarith) (compact_power_convex hs.law (by norm_num) hx))
  refine ⟨lt_of_not_ge (fun hh => (not_le_of_gt h3) (hs.two_of_many_labels ha hh)),?_,h0,?_⟩
  · have hr := compact_label_bound hs.law (a := 0) (L := 209/100) (by simpa using h0.le)
      (Finset.filter_subset (fun i => v i = 0) (positiveSupport p))
      (fun i hi => (Finset.mem_filter.mp hi).2.ge)
    exact_mod_cast hr.trans_lt compact_count_top
  intro i hi
  obtain ⟨hl,hu⟩ := hs.short_if_three ha h3 i hi
  exact ⟨hl,hu,lt_of_not_ge (fun hh => (not_le_of_gt h3) (hs.two_of_terminal_score ha hi hh))⟩

theorem PriceSolution.compact_rates (hs : PriceSolution α h p v) (ha : 123/100 ≤ α)
    (hk : 0 < p k) (hkj : p k < p j) (hji : p j < p i) :
    let d := v i - v j
    let e := v j - v k
    let s := secRate (gaussianJ p v) (v i) (v j)
    9/8 + 33*d^2/1600 ≤ s ∧ s + e + d/2 < 47/10 := by
  have hα : 1 < α := by linarith
  have hj := hk.trans hkj
  have hi := hj.trans hji
  have he : i ≠ j := by intro e; subst i; exact lt_irrefl _ hji
  have h1 := hs.ordered hα hj hji
  have h2 := hs.ordered hα hk hkj
  have hneq := hs.collinear hα hk hkj hji
  have hs' : v i-v k < 9/2 := by
    by_contra! h
    have hh := large_gap_secant hs.law hi hj he h1.le h2.le h (β := α-1) (by linarith)
    simp only [divided,if_neg h1.ne,if_neg h2.ne,sub_pos] at hh
    exact hh.ne' hneq
  have hd := sub_pos.mpr h1
  have hu : v i-v j ≤ 9/2 := by linarith
  have hb := actual_rate_lower hs.law hi hj he h1.le
  have hb' := (compact_rate_base hd.le hu).trans hb
  dsimp only
  constructor
  · rw [gaussianOddsRate, if_neg hd.ne'] at hb
    apply le_trans _ hb
    rw [le_div_iff₀ hd]
    apply le_trans _ (gaussian_odds_cubic hd.le hu)
    unfold cubic
    have ht := compact_rate_base (d := 0) le_rfl (by norm_num)
    rw [gaussianOddsRate,if_pos rfl] at ht
    linarith only [mul_le_mul_of_nonneg_right ht hd.le,
      mul_le_mul_of_nonneg_right ht (pow_nonneg hd.le 3)]
  by_contra! h
  have he' := sub_pos.mpr h2
  have h' := compact_scalar hd.le he'.le (by linarith) (by linarith) (by linarith) hb'
  have ht := secRate_transfer hs.law v h1.le h2.le
  have hβ : 0 < (23:ℝ)/100 := by norm_num
  have hw := secant_beta hβ (b := α-1) (by linarith) hd.le he'.le
    ((fall_mono he'.le (mul_le_mul_of_nonneg_left ht hβ.le)).trans_lt h')
  have hJ := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  have hh := mul_lt_mul_of_pos_left hw (rpow_pos_of_pos (hpos (v j)) (α-1))
  rw [← fall_divided hJ hpos h2.le, ← rise_divided hJ hpos h1.le] at hh
  simp only [divided, if_neg h1.ne, if_neg h2.ne] at hh
  exact hh.ne' hneq

/-- Reduction at the exact order to a finite range of active sizes.
The remaining secant test has additional geometric and score restrictions. -/
theorem PriceSolution.two_of_finite_sharp_test (hs : PriceSolution α h p v)
    (ha : triadOrder ≤ α)
    (ht : (positiveSupport p).card < 737854 →
      ((positiveSupport p).filter (fun l => v l = 0)).card < 47 →
      gaussianM p v 0 < 209/100 →
      (∀ l, 0 < p l → -(9/2) < v l ∧ v l ≤ 0 ∧ gaussianM p v (-v l) < 47/10) →
      ∀ i j k, 0 < p k → p k < p j → p j < p i →
        (∀ l, 0 < p l → v k ≤ v l ∧ v l ≤ v i) →
        (v j - v k) + (v i - v j)/2 + 33*(v i - v j)^2/1600 < 143/40 →
        0 < divided (scorePower p v triadOrder) (v i) (v j) -
          divided (scorePower p v triadOrder) (v j) (v k)) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  have ha' : 123/100 ≤ α := by linarith [triad_interval.1]
  obtain ⟨hN,h0,hM,hv⟩ := hs.compact_face ha' h3
  apply (not_le_of_gt h3)
  apply hs.two_of_triad_test ha
  intro _ i j k hk hkj hji hr
  apply ht hN h0 hM hv i j k hk hkj hji hr
  obtain ⟨hl,hu⟩ := hs.compact_rates ha' hk hkj hji
  linarith only [hl,hu]

end Selection

