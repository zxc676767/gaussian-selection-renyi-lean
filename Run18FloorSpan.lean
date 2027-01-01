import Run18FloorPrice
import Run18FloorRough
import CompactFinish

/-! For a full row with a larger exceptional atom, the score at the
ordinary labels controls the ambient dimension. -/
noncomputable section
open Real
namespace Selection

theorem floor18_label {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : 0 < s)
    (h : (n:ℝ) ≤ s * √(2*π) * exp (s^2/2)) :
    barrier18K n ≤ s + 3 := by
  have h0 : 0 < s*√(2*π) := by positivity
  have ht := log_le_log (Nat.cast_pos.mpr hn) h
  rw [log_mul h0.ne' (exp_pos _).ne',log_exp] at ht
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hb := (log_le_sub_one_of_pos h0).trans
    (sub_le_self _ zero_le_one)
  linarith only [ht,hb,mul_le_mul_of_nonneg_left floor18_normal.1 hs.le]

variable {n : ℕ} [NeZero n] {a h c : ℝ} {p v : Fin n → ℝ} {i j : Fin n}

theorem PriceSolution.floor18_labels (hs : PriceSolution a h p v) (ha : 1 < a)
    (ht : Floor18Atom p i c) (hj : j ≠ i) (hc : c ≤ p i) :
    barrier18K n ≤ gaussianM p v (-v j) + 3 := by
  have hm (k : Fin n) : p j ≤ p k := by
    rw [ht.flat j hj]
    by_cases h : k = i
    · exact h.symm ▸ hc
    exact (ht.flat k h).ge
  have hu : Finset.univ ⊆ positiveSupport p :=
    fun k _ => mem_positiveSupport.mpr (ht.pos k)
  have hl := compact_label_bound (v := v) (a := v j) ht.law le_rfl hu
    (fun k _ => hs.rank_le ha (ht.pos j) (hm k))
  rw [Finset.card_univ,Fintype.card_fin] at hl
  exact floor18_label (NeZero.pos n) (gaussianM_pos ht.law v _) hl

theorem PriceSolution.floor18_span (hs : PriceSolution a h p v) (ha : 1 < a)
    (ht : Floor18Atom p i c) (hn : 2 < n) (hj : j ≠ i)
    (hc : c ≤ p i) (hp : p i ≤ 1/2) :
    v i-v j ≤ gaussianM p v (-v j) + 13 := by
  have hv := (abs_le.mp (ht.rough hn)).2
  have hg := hs.floor18_gap ha ht (by omega) hj
  have he : barrier18K (n-1) ≤ barrier18K n :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le n 1))) (by norm_num))
  have hu := he.trans (hs.floor18_labels ha ht hj hc)
  apply le_of_mul_le_mul_left _ (show 0 < 1-p i by linarith only [hp])
  linarith only [hg,hv,hp,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-p i by linarith only [hp])]

end Selection
