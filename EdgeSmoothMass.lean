import EdgeActual
import CompactFinish

/-! A lower bound on the mass at the repeated middle level, using
the score at the same offset and an upper bound for the first log gap. -/
noncomputable section
open Real
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {i j : Fin n} {x b p q : ℝ}

theorem edge_smooth_mass_aux (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j) (hb : 0 < b)
    (hp : p < 0.3) (hq : 0 < q)
    (hm : ∀ k ∈ middleLabels (positiveSupport u) i j, c k = -x)
    (h1 : u i = b*exp p) (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q)) {L B : ℝ} (hS : gaussianM u c x ≤ L)
    (hcap : L * √(2*π) * exp (L^2/2) + 4 ≤ B) : 1 ≤ B*b := by
  have hsum := grouped_diagonal hi hj hne u (b*exp p) b (b*exp (-q)) h1 h2 h3
  rw [sum_positiveSupport hu] at hsum
  have hsub : middleLabels (positiveSupport u) i j ⊆ positiveSupport u :=
    (Finset.erase_subset j _).trans (Finset.erase_subset i _)
  have hcount := compact_label_bound (a := -x) (v := c) (L := L) hu
    (by rwa [neg_neg]) hsub (fun k hk => (hm k hk).ge)
  have hp' : exp p ≤ 3 :=
    (exp_le_exp.mpr (by linarith : p ≤ 1)).trans (by linarith [exp_one_lt_d9])
  have hq' : exp (-q) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hq.le)
  have h : exp p + ((middleLabels (positiveSupport u) i j).card : ℝ) + exp (-q) ≤ B := by
    linarith only [hp',hq',hcap,hcount]
  linarith only [hsum,mul_le_mul_of_nonneg_right h hb.le]

theorem edge_smooth_mass (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j) (hb : 0 < b)
    (hp : p < 0.3) (hq : 0 < q)
    (hm : ∀ k ∈ middleLabels (positiveSupport u) i j, c k = -x)
    (h1 : u i = b*exp p) (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q)) (hS : gaussianM u c x ≤ 3) : 1 ≤ 2190*b := by
  refine edge_smooth_mass_aux hu hi hj hne hb hp hq hm h1 h2 h3 hS ?_
  have hs : √(2*π) ≤ (2.51:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d20]⟩
  have h := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 5
  rw [← exp_nat_mul] at h
  have he : exp ((3:ℝ)^2/2) ≤ 3^5 :=
    (exp_le_exp.mpr (by norm_num : (3:ℝ)^2/2 ≤ (5:ℕ)* (1:ℝ))).trans h
  have hm' := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3))
    he (exp_pos _).le (by norm_num)
  linarith only [hm']

end Selection
