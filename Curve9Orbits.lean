import Curve9All
import Box8Limited

/-! For a fixed order window independent of the alphabet size, the
minimum and every tie can be found on the reduced two-level list. -/
noncomputable section
open Set Real
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_curve9_min_candidate (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (TwoPattern p ⌈exp h⌉₊ 0 ∨ TwoPattern p (⌈exp h⌉₊-1) 1) ∨
    ∃ l : ℕ, 1 < l ∧ 1+l ≤ n ∧ TwoPattern p 1 l :=
  reg8_pattern ha hp he (gaussian_curve9_two ha hr hp he hm)
    (gaussian_gap8_all_min_shape ha hp he (by linarith only [hr]) hm)

theorem gaussian_curve9_min_reduced_iff (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := reg8_list_orbit ha hu he (gaussian_curve9_two ha hr hu he hu')
      (gaussian_gap8_all_min_shape ha hu he (by linarith only [hr]) hu')
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_curve9_min_reduced_orbit_iff (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := reg8_list_orbit ha hp he (gaussian_curve9_two ha hr hp he hm)
      (gaussian_gap8_all_min_shape ha hp he (by linarith only [hr]) hm)
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_curve9_min_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_curve9_min_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

theorem curve9_rank_ceiling : 1+(rankN (√750):ℝ) < exp 380 := by
  have hr := rank_index_bound (show (0:ℝ) ≤ √750 by positivity) (le_refl _)
  rw [rankElementary,sq_sqrt (by norm_num : (0:ℝ) ≤ 750),
    show (750:ℝ)/2 = 375 by norm_num] at hr
  have h1 : √750 ≤ (28:ℝ) := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have h2 : √(2*π) ≤ 3 := by linarith only [long_sqrt_bound]
  have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 5
  rw [← exp_nat_mul] at he
  norm_num at he
  have h4 := mul_le_mul_of_nonneg_right he (exp_pos 375).le
  rw [← exp_add,show (5:ℝ)+375=380 by norm_num] at h4
  linarith only [h4,hr,mul_le_mul_of_nonneg_right h3 (exp_pos 375).le,add_one_le_exp 375]

theorem curve9_rank_test {β : ℝ} (hb : 1/250 ≤ β) :
    rankN (gap9Radius β) ≤ rankN (√750) := by
  have hp : 0 < β := by linarith
  have hr : gap9Radius β ≤ √750 := by
    rw [gap9Radius]
    exact sqrt_le_sqrt (show 3/β ≤ 750 from (div_le_iff₀ hp).mpr (by linarith only [hb]))
  rcases rankN_exact (gap9Radius β) with he|⟨hj,hh⟩
  · rw [he]; exact Nat.zero_le _
  exact rankN_test hj (hh.trans hr)

/-- An absolute, order-independent entropy threshold for the
two-mass conclusion, in natural logarithms. -/
theorem gaussian_curve9_entropy_two (ha : 1 < α) (hh : 380 ≤ h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  rcases le_total (α-1) (1/250) with hb|hb
  · exact gaussian_curve9_two ha hb hp he hm
  have ht : ((1 + rankN (gap9Radius (α-1)) : ℕ) : ℝ) < exp h := by
    rw [Nat.cast_add,Nat.cast_one]
    have hr : (rankN (gap9Radius (α-1)) : ℝ) ≤ (rankN (√750):ℝ) := by
      exact_mod_cast curve9_rank_test hb
    linarith only [hr,curve9_rank_ceiling,exp_le_exp.mpr hh]
  exact (smallEnd_no_repeat (gaussian_gap9_rank_min_shape ha ht hp he hm)).1

variable {v : Fin n → ℝ}

theorem curve9_box_bound (hc : Box8Case α h p v)
    (hu : 2 < (positiveMasses p).card) :
    n ≤ 1 + rankN (gap9Radius (α-1)) ∧ n ≤ 1 + rankN (√750) ∧ 1/250 < α-1 ∧ h < 380 ∧
      (1/70 ≤ α-1 → (n:ℝ) ≤ 1 + rankElementary 14.5) := by
  obtain ⟨hb,_,_,_,_,hf,hs,_,_,_,hm⟩ := hc
  have hp : 0 < α-1 := by linarith only [hb]
  have hloc : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have ha : 1 < α := sub_pos.mp hp
  have hn := hs.gap9_min_exception ha hloc (box8_exception hu)
  rw [support_all_iff.mp hf] at hn
  have hb1 : 1/250 < α-1 := by
    by_contra! hlow
    exact not_lt_of_ge (gaussian_curve9_two ha hlow hs.law hs.level hm) hu
  have hh : h < 380 := by
    by_contra! hlarge
    exact not_lt_of_ge (gaussian_curve9_entropy_two ha hlarge hs.law hs.level hm) hu
  refine ⟨hn,hn.trans (Nat.add_le_add_left (curve9_rank_test hb1.le) _),hb1,hh,fun hx => ?_⟩
  · have hh : (n:ℝ) ≤ 1 + (rankN (gap9Radius (α-1)):ℝ) := by exact_mod_cast hn
    linarith only [hh,gap9_radius_bound (β := α-1) hx]

/-- Necessity and sufficiency for the global two-level assertion,
with an absolute bound on the dimensions in the second statement. -/
theorem gaussian_curve9_box_iff :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ},
      m ≤ 1 + rankN (√750) → 1/250 < a-1 → b < 380 →
      (1/70 ≤ a-1 → (m:ℝ) ≤ 1 + rankElementary 14.5) →
      Box8Case a b q w → (positiveMasses q).card ≤ 2) := by
  constructor
  · intro h m _ q w a b _ _ _ _ hc
    obtain ⟨hb,_,_,_,_,_,hs,_,_,_,hm⟩ := hc
    exact h (by linarith only [hb] : 1 < a) hs.law hs.level hm
  intro h m _ q a b ha hq he hm
  rcases gaussian_box8_finite ha hq he hm with ht|⟨l,hl,r,w,_,hc,hu⟩
  · exact ht
  letI : NeZero l := hl
  obtain ⟨_,hn,hb,he,hh⟩ := curve9_box_bound hc hu
  exact False.elim (not_lt_of_ge (h hn hb he hh hc) hu)

end Selection


