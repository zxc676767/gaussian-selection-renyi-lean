import MergeLawTail

/-! Finite-dimensional merging. No regularity of the CDF beyond monotonicity
and the curvature assumption is required. The empty product is allowed. -/
noncomputable section
open Real Set
namespace MergeLaw

variable {ι : Type*} {F W : ℝ → ℝ} {σ p c d z : ℝ} {x : ι → ℝ}

def maxLaw (F : ℝ → ℝ) (s : Finset ι) (x : ι → ℝ) (t : ℝ) :=
  ∏ i ∈ s, scaled F (x i) t

def pnorm (p : ℝ) (s : Finset ι) (x : ι → ℝ) :=
  (∑ i ∈ s, (x i)^p)^(1/p)

def twoPositive (s : Finset ι) (x : ι → ℝ) :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 0 < x i ∧ 0 < x j

theorem merge_pair_nonneg (h : Law F) (hσ : σ = 1 ∨ σ = -1)
    (hf : ConcaveOn ℝ univ (profile F σ)) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → 0 ≤ σ*(radius p a 1 - binary F a))
    (hW : Admissible W) (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    0 ≤ σ*(stop (W * scaled F (radius p c d)) z - stop (W * (scaled F c * scaled F d)) z) ∧
    (StrictConcaveOn ℝ univ (profile F σ) → 0 < z → 0 < c → 0 < d →
      0 < σ*(stop (W * scaled F (radius p c d)) z - stop (W * (scaled F c * scaled F d)) z)) := by
  rcases hc.eq_or_lt with rfl|hc
  · have he : radius p 0 d = d := by
      rw [radius,Real.zero_rpow hp.ne',zero_add,← Real.rpow_mul hd,one_div,
        mul_inv_cancel₀ hp.ne',rpow_one]
    simp [scaled_zero,he]
  rcases hd.eq_or_lt with rfl|hd
  · have he : radius p c 0 = c := by
      rw [radius,Real.zero_rpow hp.ne',add_zero,← Real.rpow_mul hc.le,one_div,
        mul_inv_cancel₀ hp.ne',rpow_one]
    simp [scaled_zero,he]
  obtain ⟨hu,hv⟩ := merge_pair h hσ hf hp ha hW hc hd hz
  exact ⟨hu,fun hs hz' _ _ => hv hs hz'⟩

theorem pnorm_nonneg (s : Finset ι) (p : ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ pnorm p s x :=
  rpow_nonneg (Finset.sum_nonneg fun i _ => rpow_nonneg (hx i) _) _

theorem pnorm_pos {s : Finset ι} {i : ι} (p : ℝ) (hx : ∀ j, 0 ≤ x j)
    (hi : i ∈ s) (hi' : 0 < x i) : 0 < pnorm p s x := by
  apply rpow_pos_of_pos
  exact (rpow_pos_of_pos hi' p).trans_le
    (Finset.single_le_sum (f := fun j => (x j)^p) (fun j _ => rpow_nonneg (hx j) _) hi)

theorem pnorm_insert [DecidableEq ι] {s : Finset ι} {i : ι}
    (hp : 0 < p) (hx : ∀ j, 0 ≤ x j) (hi : i ∉ s) :
    pnorm p (insert i s) x = radius p (x i) (pnorm p s x) := by
  have hn : 0 ≤ ∑ j ∈ s, (x j)^p := Finset.sum_nonneg fun j _ => rpow_nonneg (hx _) _
  unfold radius pnorm
  rw [Finset.sum_insert hi,← rpow_mul hn,one_div,inv_mul_cancel₀ hp.ne',rpow_one]

theorem maxLaw_insert [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (F : ℝ → ℝ) (x : ι → ℝ) :
    maxLaw F (insert i s) x = scaled F (x i) * maxLaw F s x := by
  ext t
  simp only [maxLaw,Finset.prod_insert hi,Pi.mul_apply]

theorem merge_product (h : Law F) (hσ : σ = 1 ∨ σ = -1)
    (hf : ConcaveOn ℝ univ (profile F σ)) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → 0 ≤ σ*(radius p a 1 - binary F a))
    (s : Finset ι) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) (hW : Admissible W) :
    0 ≤ σ*(stop (W * scaled F (pnorm p s x)) z - stop (W * maxLaw F s x) z) ∧
    (StrictConcaveOn ℝ univ (profile F σ) → 0 < z → twoPositive s x →
      0 < σ*(stop (W * scaled F (pnorm p s x)) z - stop (W * maxLaw F s x) z)) := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    have he : maxLaw F ∅ x = 1 := by ext; simp [maxLaw]
    simp [he,pnorm,Real.zero_rpow (inv_pos.mpr hp).ne',scaled_zero,twoPositive]
  | @insert i s hi ih =>
    rw [maxLaw_insert hi,pnorm_insert hp hx hi]
    have h1 := merge_pair_nonneg h hσ hf hp ha hW (hx i) (pnorm_nonneg s p hx) hz
    have h2 := ih (hW.mul (h.scaled_admissible (hx i)))
    simp only [mul_assoc] at h2
    constructor
    · linarith only [h1.1,h2.1]
    intro hs hz' ht
    obtain ⟨j,hj,k,hk,hjk,hj',hk'⟩ := ht
    by_cases hi' : 0 < x i
    · have hpm : 0 < pnorm p s x := by
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact pnorm_pos p hx ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)) hk'
        exact pnorm_pos p hx hj hj'
      linarith only [h1.2 hs hz' hi' hpm,h2.1]
    have hjne : j ≠ i := fun e => hi' (e ▸ hj')
    have hkne : k ≠ i := fun e => hi' (e ▸ hk')
    have ht' : twoPositive s x :=
      ⟨j,(Finset.mem_insert.mp hj).resolve_left hjne,k,
        (Finset.mem_insert.mp hk).resolve_left hkne,hjk,hj',hk'⟩
    linarith only [h1.1,h2.2 hs hz' ht']

theorem merge_upper (h : Law F)
    (hf : ConcaveOn ℝ univ (fun t => log (hazard F t))) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → binary F a ≤ (1+a^p)^(1/p))
    (s : Finset ι) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) :
    stop (maxLaw F s x) z ≤ stop (scaled F (pnorm p s x)) z ∧
    (StrictConcaveOn ℝ univ (fun t => log (hazard F t)) → 0 < z → twoPositive s x →
      stop (maxLaw F s x) z < stop (scaled F (pnorm p s x)) z) := by
  have he : profile F 1 = fun t => log (hazard F t) := by ext; simp [profile]
  have ha' (a : ℝ) (ha0 : 0 ≤ a) : 0 ≤ 1*(radius p a 1-binary F a) := by
    rw [one_mul,sub_nonneg,radius,one_rpow,add_comm]
    exact ha a ha0
  have hh := merge_product h (Or.inl rfl) (he.symm ▸ hf) hp ha' s hx hz admissible_one
  simpa only [he,one_mul,sub_nonneg,sub_pos] using hh

theorem merge_lower (h : Law F)
    (hf : ConvexOn ℝ univ (fun t => log (hazard F t))) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → (1+a^p)^(1/p) ≤ binary F a)
    (s : Finset ι) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) :
    stop (scaled F (pnorm p s x)) z ≤ stop (maxLaw F s x) z ∧
    (StrictConvexOn ℝ univ (fun t => log (hazard F t)) → 0 < z → twoPositive s x →
      stop (scaled F (pnorm p s x)) z < stop (maxLaw F s x) z) := by
  have he : profile F (-1) = -(fun t => log (hazard F t)) := by ext; simp [profile]
  have ha' (a : ℝ) (ha0 : 0 ≤ a) : 0 ≤ (-1)*(radius p a 1-binary F a) := by
    rw [neg_one_mul,neg_sub,sub_nonneg,radius,one_rpow,add_comm]
    exact ha a ha0
  have hh := merge_product h (Or.inr rfl) (he.symm ▸ hf.neg) hp ha' s hx hz admissible_one
  simp only [he,one_mul,neg_one_mul,neg_sub,sub_nonneg,sub_pos] at hh
  exact ⟨hh.1,fun hs => hh.2 hs.neg⟩

end MergeLaw
