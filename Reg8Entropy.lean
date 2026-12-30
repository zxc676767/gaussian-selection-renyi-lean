import RenyiLaw

/-! An entropy bound from one dominant mass. No positivity
assumption is required outside the actual support. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u : Fin n → ℝ} {α d : ℝ} {i k : Fin n}

theorem reg8_one_log (hu : Law u) (ha : 1 < α) (hi : 0 < u i) :
    (α-1)*entropy α u ≤ -α*log (u i) := by
  have hl : (u i)^α ≤ ∑ l, (u l)^α :=
    Finset.single_le_sum (f := fun l => (u l)^α) (s := Finset.univ)
      (fun l _ => Real.rpow_nonneg (hu.1 l) α) (Finset.mem_univ i)
  have h := log_le_log (rpow_pos_of_pos hi α) hl
  rw [log_rpow hi] at h
  unfold entropy
  rw [show α-1 = -(1-α) by ring,neg_mul,mul_div_cancel₀ _ (sub_neg.mpr ha).ne]
  linarith only [h]

theorem reg8_mass_bound (hu : Law u) (hk : 0 < u k) (hki : u k < u i)
    (hm : ∀ l, l ≠ i → u l ≤ u k) :
    1 ≤ u i + ((positiveSupport u).card:ℝ)*u k := by
  have hi := mem_positiveSupport.mpr (hk.trans hki)
  have hle (l : Fin n) (_hl : l ∈ positiveSupport u) :
      u l ≤ (if l = i then u i else 0) + u k := by
    by_cases he : l = i
    · subst l; simp [hk.le]
    simpa [he] using hm l he
  have ht := Finset.sum_le_sum hle
  rw [sum_positiveSupport hu,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hi,
    Finset.sum_const,nsmul_eq_mul] at ht
  exact ht

theorem reg8_entropy_bound (hu : Law u) (ha : 1 < α) (hk : 0 < u k) (hki : u k < u i)
    (hd : d < (α-1)*log (u i/u k)) (hm : ∀ l, l ≠ i → u l ≤ u k) :
    entropy α u < α/(α-1)*(((positiveSupport u).card:ℝ)*exp (-(d/(α-1)))) := by
  have hi := hk.trans hki
  have ha0 := zero_lt_one.trans ha
  have hb := sub_pos.mpr ha
  have hlog := (div_lt_iff₀ hb).mpr (show d < log (u i/u k)*(α-1) by rw [mul_comm];exact hd)
  have he := exp_lt_exp.mpr (neg_lt_neg hlog)
  rw [exp_neg,exp_log (div_pos hi hk),inv_div] at he
  have hn : (0:ℝ) < (positiveSupport u).card := Nat.cast_pos.mpr (support_pos hu)
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hi).mp he) hn
  have h2 : 1/u i - 1 < ((positiveSupport u).card:ℝ)*exp (-(d/(α-1))) := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hi]
    linarith only [reg8_mass_bound hu hk hki hm,h1]
  have h3 := (log_le_sub_one_of_pos (one_div_pos.mpr hi)).trans_lt h2
  rw [one_div,log_inv] at h3
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [← mul_assoc,mul_div_cancel₀ _ hb.ne']
  exact (reg8_one_log hu ha hi).trans_lt (by
    simpa only [mul_neg,neg_mul] using mul_lt_mul_of_pos_left h3 ha0)

end Selection
