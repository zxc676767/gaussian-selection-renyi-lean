import Circle12Weights

noncomputable section
namespace Selection

def Node12Similar (a b : ℝ) : Prop := a ≤ 521/500*b ∧ b ≤ 521/500*a

theorem node12_walk {f : ℕ → ℝ}
    (hs : ∀ i ∈ circle12Idx, i ≠ 0 → Node12Similar (f i) (f (i-1)))
    {i j : ℕ} (hle : i ≤ j) (hj : j < 23) :
    f j ≤ (521/500:ℝ)^(j-i)*f i ∧ f i ≤ (521/500:ℝ)^(j-i)*f j := by
  induction j, hle using Nat.le_induction with
  | base => simp
  | succ j hj' ih =>
    have h := hs (j+1) (by rwa [circle12Idx,Finset.mem_range]) (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [show j+1-i = j-i+1 by omega,pow_succ]
    obtain ⟨ha,hb⟩ := ih (by omega)
    constructor
    · exact h.1.trans ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 521/500)).trans
        (le_of_eq (by ring)))
    · rw [mul_assoc]
      exact hb.trans (mul_le_mul_of_nonneg_left h.2 (by positivity))

theorem node12_spread {f : ℕ → ℝ}
    (hs : ∀ i ∈ circle12Idx, i ≠ 0 → Node12Similar (f i) (f (i-1)))
    {i : ℕ} (hi : i ∈ circle12Idx) :
    |f i - f 11| ≤ (circle12r i-1)*f 11 := by
  rw [circle12Idx,Finset.mem_range] at hi
  have h : f i ≤ circle12r i * f 11 ∧ f 11 ≤ circle12r i * f i := by
    unfold circle12r circle12Rad circle12Abs
    rcases le_total 11 i with h|h
    · rw [Nat.sub_eq_zero_of_le h, add_zero]
      exact node12_walk hs h hi
    · rw [Nat.sub_eq_zero_of_le h, zero_add]
      exact (node12_walk hs h (by norm_num)).symm
  apply abs_sub_le_iff.mpr
  refine ⟨by linarith only [h.1],?_⟩
  rcases le_total (f i) (f 11) with hle|hle
  · have he := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (circle12_r_ge i))
    linarith only [h.2,he]
  · have ht : f 11 ≤ circle12r i * f 11 := hle.trans h.1
    linarith only [hle,ht]

end Selection
