import Curve10RefAll
import Curve10Local
import Box8Limited

/-! A second cutoff from the middle score, independent of the rank tail. -/
noncomputable section
open Real Set Finset
namespace Selection
variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h : ℝ}

theorem curve10_ref_rank_mono {x y : ℝ} (h : x ≤ y) : rankN x ≤ rankN y := by
  rcases rankN_exact x with he|⟨hj,hh⟩
  · rw [he]; exact Nat.zero_le _
  exact rankN_test hj (hh.trans h)

theorem curve10_ref_rank_ceiling {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 111) :
    1+(rankN (√a):ℝ) < exp (a/2+3.5) := by
  have hr := rank_index_bound (show (0:ℝ) ≤ √a by positivity) (le_refl _)
  rw [rankElementary,sq_sqrt ha] at hr
  have h1 : √a ≤ (10.6:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩
  have h2 : √(2*π) ≤ 2.6 := by linarith only [long_sqrt_bound]
  have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
  rw [← exp_nat_mul] at he
  norm_num at he
  have h4 := mul_le_mul he (add_one_le_exp 0.5) (by norm_num) (exp_pos _).le
  rw [← exp_add,show (3:ℝ)+0.5=3.5 by norm_num] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos (a/2)).le
  rw [← exp_add] at h5
  linarith only [ha,h5,hr,mul_le_mul_of_nonneg_right h3 (exp_pos (a/2)).le,add_one_le_exp (a/2)]

theorem PriceSolution.curve10_ref_rank_low (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/37)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (h3 : 2 < (positiveMasses p).card) :
    (positiveSupport p).card ≤ 1 + rankN (√77.7) := by
  obtain ⟨i,j,k,hj,hjk,hki,hm'⟩ := (hs.short9_min_shape ha (Or.inl hr) hm).labels h3
  have hd := hs.curve10_ref_ceiling ha hr hj hjk hki hm' hm h3
  have hlo : 1/70 < α-1 := lt_of_not_ge fun hb =>
    not_lt_of_ge (hs.curve10_ref_two ha hb hm) h3
  have hS : gaussianM p v (-v k) ≤ √77.7 := by
    by_contra! hS
    have h8 : 8 ≤ gaussianM p v (-v k) :=
      ((Real.le_sqrt (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) ≤ 77.7)).mpr (by norm_num)).trans hS.le
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hS.le 2
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 77.7)] at hsq
    have he : 1.11 ≤ (α-1)*(gaussianM p v (-v k))^2 := by
      linarith only [hlo,mul_le_mul_of_nonneg_left hsq (sub_pos.mpr ha).le]
    exact hs.curve10_ref_block ha hr (Or.inr ⟨h8,he⟩) hd hj hjk hki hm' hm
  have hl (l : Fin n) (h : l ∈ (positiveSupport p).erase j) : p k ≤ p l := by
    rcases mem_erase.mp h with ⟨h1,h2⟩
    by_cases e : l = i
    · exact e.symm ▸ hki.le
    exact (hm' l (mem_positiveSupport.mp h2) e h1).ge
  have hc := rankN_size hs.law (erase_subset j (positiveSupport p))
    (fun l h => hs.rank_le ha (hj.trans hjk) (hl l h)) hS
  rw [card_erase_of_mem (mem_positiveSupport.mpr hj)] at hc
  omega

theorem PriceSolution.curve10_ref_rank (hs : PriceSolution α h p v) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (h3 : 2 < (positiveMasses p).card) :
    (positiveSupport p).card ≤ 1 + rankN (√111) := by
  rcases le_total (α-1) (1/37) with hb|hb
  · exact (hs.curve10_ref_rank_low ha hb hm h3).trans
      (Nat.add_le_add_left (curve10_ref_rank_mono (sqrt_le_sqrt (by norm_num : (77.7:ℝ) ≤ 111))) _)
  have hr : gap9Radius (α-1) ≤ √111 := by
    rw [gap9Radius]
    exact sqrt_le_sqrt (show 3/(α-1) ≤ 111 from
      (div_le_iff₀ (sub_pos.mpr ha)).mpr (by linarith only [hb]))
  exact (hs.gap9_min_exception ha hm (box8_exception h3)).trans
    (Nat.add_le_add_left (curve10_ref_rank_mono hr) _)

omit [NeZero n] in
theorem curve10_ref_rank_entropy (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 111)
    (hn : (positiveSupport p).card ≤ 1 + rankN (√a)) : h < a/2+3.5 := by
  have hl := entropy_support_lower_bound hp ha
  rw [he] at hl
  have ht := Nat.ceil_le.mp (hl.trans hn)
  rw [Nat.cast_add,Nat.cast_one] at ht
  exact exp_lt_exp.mp (ht.trans_lt (curve10_ref_rank_ceiling ha0 ha1))

end Selection
