import Run18Fast
import Mathlib.Data.Nat.Choose.Sum

/-! The number of labeled laws admitted by a layer grows at most
linearly with depth. The dimension factor needs no factorial. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

theorem run18_hits_le (n k l : ℕ) (a h : ℝ) (d : ℕ) :
    (run18Hits n k l a h d).card ≤ if l = 0 then 1 else d := by
  by_cases hl : l = 0
  · rw [if_pos hl]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    simp [run18Normalize,hl]
  rw [if_neg hl]
  unfold run18Hits
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range d))

theorem run18_binomial (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), n.choose k * (n-k)) = 2^(n-1) * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ,Nat.sub_self,mul_zero,add_zero,Nat.succ_sub_one]
    simp_rw [← Nat.choose_mul_succ_eq]
    rw [← Finset.sum_mul,Nat.sum_range_choose]

theorem run18_bound (n : ℕ) (a h : ℝ) (d : ℕ) :
    run18Size n a h d ≤ 2^n + 2^(n-1)*n*d := by
  let w := fun r : ℕ × ℕ => n.choose r.1 * (n-r.1).choose r.2 *
    (if r.2 = 0 then 1 else d)
  have hsub : fill15UpperRows n h ⊆ Finset.range (n+1) ×ˢ Finset.range 2 := by
    rintro ⟨k,l⟩ hr
    obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hr
    change k+l < n at hl
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),
      (Finset.mem_product.mp ht).2⟩
  have hsum : run18Size n a h d ≤ ∑ r ∈ fill15UpperRows n h, w r :=
    Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (run18_hits_le n r.1 r.2 a h d)
  refine (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _))).trans_eq ?_
  rw [Finset.sum_product]
  have he (k : ℕ) : (∑ l ∈ Finset.range 2, w (k,l)) =
      n.choose k + n.choose k * (n-k) * d := by
    simp [Finset.sum_range_succ,w]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Nat.sum_range_choose,← Finset.sum_mul,run18_binomial]

variable {n d : ℕ} [NeZero n] {a h : ℝ}

theorem run18_cap (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hc : Upper17Complete n a h d) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard ≤ 2^n + 2^(n-1)*n*d := by
  rw [run18_exact ha hh hc]
  exact run18_bound n a h d

end Selection

