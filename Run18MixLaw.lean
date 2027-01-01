import RenyiLaw

/-! Price bookkeeping for disjoint parts of a law on a fixed alphabet. -/
noncomputable section
open Set
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ} {b : ℝ}

def mix18P (b : ℝ) (p q : Fin n → ℝ) (i : Fin n) := b*p i + (1-b)*q i

theorem mix18_law (hp : Law p) (hq : Law q) (hb : b ∈ Icc (0:ℝ) 1) :
    Law (mix18P b p q) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg hb.1 (hp.1 i))
      (mul_nonneg (sub_nonneg.mpr hb.2) (hq.1 i))
  simp only [mix18P,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,hq.2]
  ring

theorem mix18_mem (hp : Law p) (hq : Law q) (hb : b ∈ Ioo (0:ℝ) 1) (i : Fin n) :
    0 < mix18P b p q i ↔ 0 < p i ∨ 0 < q i := by
  have h := sub_pos.mpr hb.2
  unfold mix18P
  constructor
  · intro he
    by_contra! hn
    exact he.not_le (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.1.le hn.1)
      (mul_nonpos_of_nonneg_of_nonpos h.le hn.2))
  rintro (hi|hi)
  · exact add_pos_of_pos_of_nonneg (mul_pos hb.1 hi) (mul_nonneg h.le (hq.1 i))
  exact add_pos_of_nonneg_of_pos (mul_nonneg hb.1.le (hp.1 i)) (mul_pos h hi)

theorem mix18_other (hq : Law q) (hd : Disjoint (positiveSupport p) (positiveSupport q))
    {i : Fin n} (hi : 0 < p i) : q i = 0 := by
  refine (hq.1 i).antisymm' (le_of_not_gt fun hh => ?_)
  exact Finset.disjoint_left.mp hd (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hh)

theorem mix18_dot (hp : Law p) (a d : Fin n → ℝ) (u : ℝ)
    (he : ∀ i, 0 < p i → d i = a i - u) :
    ∑ i, p i*d i = (∑ i, p i*a i) - u := by
  calc
    _ = ∑ i, p i*(a i-u) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (hp.1 i).eq_or_lt with h|h
      · rw [←h,zero_mul,zero_mul]
      rw [he i h]
    _ = _ := by simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hp.2,one_mul]

theorem mix18_split (p q d : Fin n → ℝ) (b : ℝ) :
    ∑ i, mix18P b p q i * d i =
      b * (∑ i, p i*d i) + (1-b) * ∑ i, q i*d i := by
  simp only [mix18P,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

end Selection
