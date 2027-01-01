import Run18RareDistribution

/-! A common supporting line for logarithms of shifted Gaussian cdfs. -/
noncomputable section
open Real Set
namespace Selection

theorem race18_tangent (v x : ℝ) :
    log (gaussianPhi x) ≤ log (gaussianPhi v)+gaussianOmega v * (x-v) := by
  have hd (t : ℝ) : HasDerivAt (fun y => log (gaussianPhi y)) (gaussianOmega t) t :=
    (gaussianPhi_deriv t).log (gaussianPhi_pos t).ne'
  have hc : Continuous (fun y => log (gaussianPhi y)) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hh {a b : ℝ} (h : a < b) : ∃ c ∈ Ioo a b,
      gaussianOmega c * (b-a) = log (gaussianPhi b) - log (gaussianPhi a) := by
    obtain ⟨c,hh,hy⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn (fun t _ => hd t)
    exact ⟨c,hh,(eq_div_iff (sub_pos.mpr h).ne').mp hy⟩
  rcases lt_trichotomy v x with h|h|h
  · obtain ⟨c,hh',hy⟩ := hh h
    linarith only [hy,mul_lt_mul_of_pos_right (gaussianOmega_strictAnti hh'.1) (sub_pos.mpr h)]
  · rw [h,sub_self,mul_zero,add_zero]
  obtain ⟨c,hh',hy⟩ := hh h
  linarith only [hy,mul_lt_mul_of_pos_right (gaussianOmega_strictAnti hh'.2) (sub_pos.mpr h)]

theorem race18_product {n : ℕ} (hn : 1 < n) (i : Fin n) (a : Fin n → ℝ) (v : ℝ) :
    (∏ j ∈ Finset.univ.erase i, gaussianPhi (v+value18A i a + -a j)) ≤
      (gaussianPhi v)^(n-1) := by
  have h : 0 < ∏ j ∈ Finset.univ.erase i, gaussianPhi (v+value18A i a + -a j) :=
    Finset.prod_pos fun _ _ => gaussianPhi_pos _
  have hm : (↑(n-1 : ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [←log_le_log_iff h (pow_pos (gaussianPhi_pos _) _),log_pow,
     log_prod _ _ (fun _ _ => (gaussianPhi_pos _).ne')]
  apply (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) =>
    race18_tangent v (v+value18A i a + -a j)).trans
  simp_rw [show ∀ y : ℝ, v+value18A i a + -y-v = value18A i a-y by intro y;ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,value18A,
    mul_div_cancel₀ _ hm,sub_self,mul_zero,add_zero]

end Selection
