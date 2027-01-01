import Run18FloorSandwich

/-! A rough constant error is useful after multiplication by the square
root of the excess order. -/
noncomputable section
open Real Set ProbabilityTheory
namespace Selection

theorem floor18_K {m : ℕ} (hm : 1 < m) : 1 ≤ barrier18K m := by
  have hp : 0 < (m:ℝ) := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hi : (m:ℝ)⁻¹ ≤ 1/2 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  apply Real.le_sqrt_of_sq_le
  linarith only [h,hi]

theorem floor18_normal : √(2*π) ≤ 3 ∧ barrier18C ≤ 1 := by
  have hl : 1 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three])
  exact ⟨Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_four]⟩,
    inv_le_one_of_one_le₀ hl⟩

theorem floor18_profile {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ bin18G x ∧ bin18G x ≤ 1 := by
  obtain ⟨t,rfl⟩ := bin18_inverse hx
  rw [bin18_profile,barrier18_pdf]
  exact ⟨mul_nonneg value18_constant.le (exp_pos _).le,
    (mul_le_of_le_one_right value18_constant.le (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))).trans
        floor18_normal.2⟩

theorem Floor18Atom.rough {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n} {c : ℝ}
    (s : Floor18Atom p i c) (hn : 2 < n) :
    |gaussianWidth p - (1-p i)*barrier18K (n-1)| ≤ 5 := by
  have he := s.error hn
  have hk := floor18_K (show 1 < n-1 by omega)
  have hp := zero_lt_one.trans_le hk
  have hb := (s.mass (by omega)).1
  have hg := floor18_profile hb
  have h1 := (abs_le.mp (he.trans ((div_le_self (sqrt_nonneg _) hk).trans floor18_normal.1)))
  have hd := value18_diff hk
  have ht : barrier18K (n-1)-value18L (barrier18K (n-1)) ≤ 2 :=
    hd.2.trans ((div_le_iff₀ hp).mpr (by linarith only [log_le_sub_one_of_pos hp]))
  have hv := mul_nonneg (sub_nonneg.mpr hb.2.le) hd.1
  have hu := mul_le_of_le_one_left hd.1 (sub_le_self _ hb.1.le)
  unfold value18Main at h1
  rw [abs_le]
  constructor
  · linarith only [h1.1,hu,ht,hg.1]
  linarith only [h1.2,hv,hg.2]

end Selection
