import Grow18Compact

/-! The full-support interval can also be chosen uniformly in
the entropy level, away from zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {a : ℝ}

theorem grow18_log_tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (ha : 1 < a) :
    x + ((a-1)*(x*log x) - x*log z) ≤ x^a/z := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_rpow (by linarith : a ≠ 0)]
    simp
  have he : x^a/z = x * exp ((a-1)*log x - log z) := by
    rw [rpow_def_of_pos h,exp_sub,exp_log hz,←mul_div_assoc]
    conv_rhs => lhs; lhs; rw [←exp_log h]
    rw [←exp_add]
    congr 2
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((a-1)*log x - log z)) h.le]

theorem grow18_renyi (hp : Law p) (ha : 1 < a) : entropy a p ≤ -seed18Sum p := by
  let z := ∑ i, p i^a
  have hz : 0 < z := power_sum_pos hp a
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => grow18_log_tangent (hp.1 i) hz ha)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    hp.2,←Finset.sum_div,div_self hz.ne'] at h
  change log z / (1-a) ≤ -seed18Sum p
  rw [div_le_iff_of_neg (sub_neg.mpr ha)]
  unfold seed18Sum
  linarith only [h]

theorem grow18_zero (hp : Law p) (hs : (positiveSupport p).card = 1) :
    seed18Sum p = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  have hv := sum_positiveSupport hp
  rw [hi,Finset.sum_singleton] at hv
  unfold seed18Sum
  rw [← Finset.sum_subset (Finset.subset_univ (positiveSupport p))
    (f := fun k => p k * log (p k)) (by
      intro k _ hk
      have h := le_antisymm (le_of_not_gt (fun h => hk (mem_positiveSupport.mpr h))) (hp.1 k)
      change p k * log (p k) = 0
      rw [h,zero_mul]),hi,Finset.sum_singleton,hv,log_one,mul_zero]

variable [NeZero n]

theorem grow18_positive (hp : Law p) (hs : seed18Sum p < 0) : 0 < gaussianWidth p := by
  have h : 1 < (2:ℝ) := by norm_num
  have he := (entropy_nonneg hp h).lt_of_ne
    (fun he => hs.ne (grow18_zero hp ((entropy_eq_zero_iff hp h).mp he.symm)))
  obtain ⟨q,hq,hz,hm⟩ := orbit11_min_achieved h
    (show (0:ℝ) ∈ Icc 0 (log n) from ⟨le_rfl,he.le.trans (entropy_le_log hp h)⟩)
  exact (orbit12_nonneg hq).trans_lt (gaussian_min_strict h hq hp (hz.trans_lt he)
    (by rw [hz]; exact hm))

theorem grow18_renyi_full (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (1:ℝ), ∀ a ∈ Ioo 1 b, ∀ h ≥ ε, ∀ p : Fin n → ℝ,
      Orbit11Opt false a h p → (positiveSupport p).card = n := by
  have hs : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  have ht : IsCompact {q : Fin n → ℝ | Law q ∧ seed18Sum q ≤ -ε} :=
    hs.of_isClosed_subset (hs.isClosed.isClosed_le (grow18_continuous n).continuousOn
      continuousOn_const) (fun _ h => h.1)
  have hg := grow18_compact ht (fun _ h => h.1)
    (fun _ h => grow18_positive h.1 (h.2.trans_lt (neg_neg_of_pos hε)))
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  refine ⟨b,hb,?_⟩
  intro a ha u hu q ho
  have he := grow18_renyi ho.1 ha.1
  have hq : seed18Sum q ≤ -ε := by linarith only [hu,ho.2.1,he]
  exact h ha q ⟨ho.1,hq⟩ (by rw [ho.2.1]; exact ho)

end Selection
