import Short9Order
import Short9Inner

/-! A lower entropy threshold and a two-stage exclusion for the bounded window. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.short9_axis_slope (hs : PriceSolution α h p v)
    {t : ℝ} (ht : 0 ≤ t) (hm : 11/3 ≤ gaussianM p v t) :
    5/14 ≤ deriv (gaussianM p v) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,he,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  by_contra! h
  have hl : 3.1 ≤ millsL z := by
    by_contra! hn
    have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
    rw [he] at h0
    have hh : 0.55 ≤ gaussianM p v t - millsL z := by linarith only [hm,hn]
    linarith only [h0,hd,h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.55) hh 2]
  have h0 := short9_stein (fun r => gap9_stein_point (c := 0.9) (d := 0.82)
    (C := 2.8) (K := 3.1) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => gap9_high_chord h he) s z r hl hz')
  rw [he] at h0
  linarith only [h0,hd,h,sq_nonneg (gaussianM p v t-millsL z)]

theorem PriceSolution.short9_axis_barrier (hs : PriceSolution α h p v)
    (hm : 11/3 ≤ gaussianM p v 0) {t : ℝ} (ht : 0 < t)
    (hu : gaussianM p v t ≤ 5) :
    1.25 ≤ gaussianM p v t-t ∧ (gaussianM p v t ≤ 3.75 → 2.6 ≤ gaussianM p v t-t) := by
  have h (s : ℝ) := ((gaussianM_smooth hs.law v).1 s).hasDerivAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (gaussianM p v) (deriv (gaussianM p v)) ht
    (fun s _ => (h s).continuousAt.continuousWithinAt) (fun s _ => h s)
  have hh := hs.short9_axis_slope hz.1.le (hm.trans (gaussianM_increasing hs.law v hz.1).le)
  rw [he,sub_zero,le_div_iff₀ ht] at hh
  constructor
  · linarith only [hh,hm,hu]
  intro ht
  linarith only [hh,hm,ht]


theorem short9_axis_threshold : 1-log (normalLoss (11/3)) ≤ 10.3 := by
  have he : log ((11/3)+1) ≤ 1.56 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < (11/3)+1)).mpr
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num,SharpGap.den]
  apply (gap8_threshold_bound (show (0:ℝ) < (11/3) by norm_num)).trans
  exact (add_le_add le_rfl he).trans (by norm_num)

theorem PriceSolution.short9_axis_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/37 ∨ 11/3 ≤ gaussianM p v 0) :
    (positiveMasses p).card ≤ 3 := by
  rcases hr with hr|hr
  · exact hs.short9_amp_three ha (Or.inl hr)
  by_contra! h
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨t,ht,_,hm,_,_,_,_,hbad,_⟩ := hs.gap8_five_compact ha h
  obtain ⟨h1,h2⟩ := hs.short9_axis_barrier hr ht hm.le
  rcases le_total (gaussianM p v t) 3.75 with hu|hu
  · have h3 := hr.trans (gaussianM_increasing hs.law v ht).le
    have hd := short9_inner_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le
      (by linarith only [h3]) hu (h2 hu)
    linarith only [hbad,hd]
  have hd := short9_dual_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le hu hm.le h1
  linarith only [hbad,hd]

theorem PriceSolution.short9_axis_window (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let M := gaussianM p v
    let β := α-1
    1/37 < β ∧ M 0 < 11/3 ∧ β*h < α*10.3 ∧
      ∃ t : ℝ, 0 < t ∧ t < 10 ∧ M t < 5 ∧
        (M t < 3 ∨ M t-t < 13/5) ∧ (M t < 3.75 ∨ M t-t < 1.25) ∧
        1/10 ≤ β*(M t)^2 ∧ β*(M t)^2 < 1 ∧ deriv M t = β*(M t)^2 ∧
        log (1+β*t*M t)/β ≤ logGap (gaussianJ p v) t ∧
        2*(deriv M t)^2 ≤ M t * deriv (deriv M) t := by
  intro M β
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hβ,_,_,t,ht,hu,hm,hor,hL,hU,he,hlog,hbad⟩ := hs.short9_amp_window ha h4
  have hr : M t < 3 ∨ M t-t < 13/5 := by
    by_contra! h
    have hd := short9_inner_gap hs.law (fun i hi => (hv i hi).1) hs.top ht.le h.1 h.2
    linarith only [hbad,hd]
  have h0 : M 0 < 11/3 := lt_of_not_ge (fun h => h4.not_le (hs.short9_axis_three ha (Or.inr h)))
  refine ⟨hβ,h0,?_,t,ht,hu,hm,hr,hor,hL,hU,he,hlog,hbad⟩
  by_contra! hh
  exact h0.not_le (hs.gap8_entropy_score ha
    ((mul_le_mul_of_nonneg_left short9_axis_threshold (zero_lt_one.trans ha).le).trans hh))

theorem gaussian_short9_axis [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) (hr : α-1 ≤ 1/37 ∨ α*10.3 ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  have h (v : Fin n → ℝ) (hs : PriceSolution α h p v) :
      (positiveMasses p).card ≤ 3 := by
    apply hs.short9_axis_three ha
    exact hr.imp_right (fun h0 => hs.gap8_entropy_score ha
      ((mul_le_mul_of_nonneg_left short9_axis_threshold (zero_lt_one.trans ha).le).trans h0))
  rcases hm with hm|hm
  · obtain ⟨v,hs⟩ := min_solution ha hp he hm
    exact h v hs
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact (near_entropy_endpoint ha hp he (Or.inl h0.symm)).trans (by decide)
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact (near_entropy_endpoint ha hp he (Or.inr hu)).trans (by decide)
  obtain ⟨v,hs,_⟩ := max_solution ha hh hu hp he hm
  exact h v hs

end Selection