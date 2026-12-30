import NearDimension

/-! The explicit low-order windows apply to global extrema, without an
input price or multiplier. The dimension bound can be taken to be the
actual support size. The two entropy endpoints are included. -/
noncomputable section
open Real Set
namespace Selection

def NearExtremaRange (α : ℝ) (N : ℕ) : Prop :=
  (α-1)*(2 + (8/3)*log (2*(N:ℝ))) ≤ 1/250 ∨
    (α ≤ 1+1/250 ∧ (α-1)*(1+(N:ℝ)/3)^2 ≤ 1/10) ∨
    (α ≤ 1+1/250 ∧ N ≤ 12)

theorem NearExtremaRange.restrict {α : ℝ} {N d : ℕ}
    (h : NearExtremaRange α d) (ha : 1 < α) (hp : 0 < N) (hd : N ≤ d) :
    NearExtremaRange α N := by
  have hb := (sub_pos.mpr ha).le
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hp
  have hle : (N:ℝ) ≤ d := by exact_mod_cast hd
  rcases h with h|⟨hl,h⟩|⟨hl,h⟩
  · left
    refine (mul_le_mul_of_nonneg_left ?_ hb).trans h
    have hg := log_le_log (show 0 < 2*(N:ℝ) by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num))
    linarith only [hg]
  · refine Or.inr (Or.inl ⟨hl,?_⟩)
    refine (mul_le_mul_of_nonneg_left ?_ hb).trans h
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hle]) 2
  exact Or.inr (Or.inr ⟨hl,hd.trans h⟩)

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.near_range (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card) : (positiveMasses p).card ≤ 3 := by
  rcases hr with h|⟨hl,h⟩|⟨hl,h⟩
  · exact hs.three_near_log ha h
  · exact hs.three_of_near_card ha hl h
  exact hs.three_near_twelve ha hl h

theorem near_entropy_endpoint (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hh : h = 0 ∨ h = log n) : (positiveMasses p).card ≤ 1 := by
  rcases hh with h|h
  · unfold positiveMasses
    exact Finset.card_image_le.trans_eq ((entropy_eq_zero_iff hp ha).mp (he.trans h))
  have hu := (entropy_eq_log_iff hp ha).mp (he.trans h)
  apply Finset.card_le_one.mpr
  intro a ha' b hb'
  obtain ⟨i,_,rfl⟩ := mem_positiveMasses.mp ha'
  obtain ⟨j,_,rfl⟩ := mem_positiveMasses.mp hb'
  exact (hu i).trans (hu j).symm

variable [NeZero n]

theorem gaussian_near_min_three (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  obtain ⟨v,hs⟩ := min_solution ha hp he hm
  exact hs.near_range ha hr

theorem gaussian_near_max_three (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact (near_entropy_endpoint ha hp he (Or.inl h0.symm)).trans (by decide)
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact (near_entropy_endpoint ha hp he (Or.inr hu)).trans (by decide)
  obtain ⟨v,hs,_⟩ := max_solution ha hh hu hp he hm
  exact hs.near_range ha hr

theorem gaussian_near_face_three (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 :=
  hm.elim (gaussian_near_min_three ha hp he hr) (gaussian_near_max_three ha hp he hr)

theorem gaussian_near_three (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : NearExtremaRange α n)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 :=
  gaussian_near_face_three ha hp he
    (hr.restrict ha (support_pos hp) (by simpa using (positiveSupport p).card_le_univ)) hm

end Selection
