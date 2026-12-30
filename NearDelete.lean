import RenyiLaw

/-! Entropy cost of deleting a small coordinate. The other entries can
vanish. The strict inequality is supplied before applying Jensen. -/
noncomputable section
open Real
namespace Selection

theorem near_delete {n : ℕ} {p : Fin n → ℝ} {α D : ℝ} {j : Fin n}
    (hp : Law p) (ha : 1 < α) (hD : 0 < D) (hj : p j < exp (-D)) (hn : 1 < n) :
    entropy α p < log ((n:ℝ)-1) - α/(α-1)*log (1-exp (-D)) := by
  let s := Finset.univ.erase j
  let k : ℝ := (n:ℝ)-1
  have hk : 0 < k := sub_pos.mpr (by exact_mod_cast hn : (1:ℝ) < n)
  have hc : (s.card : ℝ) = k := by
    unfold s k
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub hn.le,Nat.cast_one]
  have hw : ∑ _i ∈ s, k⁻¹ = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,hc,mul_inv_cancel₀ hk.ne']
  have hsum : ∑ i ∈ s, p i = 1-p j := by
    rw [eq_sub_iff_add_eq]
    exact (Finset.sum_erase_add Finset.univ p (Finset.mem_univ j)).trans hp.2
  have hpow : ∑ i ∈ s, (p i)^α ≤ ∑ i, (p i)^α :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => rpow_nonneg (hp.1 i) _)
  have hd : ∀ i ∈ s, p i ∈ Set.Ici (0:ℝ) := fun i _ => hp.1 i
  have hJ := (strictConvexOn_rpow ha).convexOn.map_sum_le
    (w := fun _ : Fin n => k⁻¹) (fun _ _ => (inv_pos.mpr hk).le) hw hd
  simp only [smul_eq_mul,← Finset.mul_sum,hsum] at hJ
  have hδ : 0 < 1-exp (-D) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hD))
  have hx := mul_pos (inv_pos.mpr hk) hδ
  have hl := rpow_lt_rpow hx.le
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hj 1) (inv_pos.mpr hk)) (zero_lt_one.trans ha)
  have ht := mul_lt_mul_of_pos_left (hl.trans_le hJ) hk
  rw [← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul] at ht
  have hlog := log_lt_log (mul_pos hk (rpow_pos_of_pos hx _)) (ht.trans_le hpow)
  rw [log_mul hk.ne' (rpow_pos_of_pos hx _).ne',log_rpow hx,
    log_mul (inv_pos.mpr hk).ne' hδ.ne',log_inv] at hlog
  have he : α/(α-1)*(1-α) = -α := by
    rw [← neg_sub α 1,mul_neg,div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
  change entropy α p < log k - α/(α-1)*log (1-exp (-D))
  rw [entropy,div_lt_iff_of_neg (sub_neg.mpr ha)]
  linarith only [hlog,congrArg (fun t : ℝ => t*log (1-exp (-D))) he]

end Selection
