import PowerProfile

/-! The larger entries have common mass a/k, the smaller ones (1-a)/l.
The endpoints of the open branch correspond to losing a level, either by
coalescence or by dropping the smaller entries. -/
noncomputable section
namespace Selection
variable {k l : ℕ} {α h a : ℝ}

def twoPower (k l : ℕ) (α a : ℝ) : ℝ :=
  (k:ℝ) * (a/k) ^ α + (l:ℝ) * ((1-a)/l) ^ α

theorem twoPower_derivative (hk : 0 < k) (hl : 0 < l) (hα : 1 < α) (a : ℝ) :
    HasDerivAt (twoPower k l α)
      (α * ((a/(k:ℝ)) ^ (α-1) - ((1-a)/(l:ℝ)) ^ (α-1))) a := by
  have hk' : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hl' : (l:ℝ) ≠ 0 := (Nat.cast_pos.mpr hl).ne'
  have h₁ := (((hasDerivAt_id' a).div_const (k:ℝ)).rpow_const
    (Or.inr hα.le)).const_mul (k:ℝ)
  have h₂ := ((((hasDerivAt_id' a).const_sub 1).div_const (l:ℝ)).rpow_const
    (Or.inr hα.le)).const_mul (l:ℝ)
  unfold twoPower
  convert h₁.add h₂ using 1
  field_simp
  ring

theorem twoPower_continuous (hk : 0 < k) (hl : 0 < l) (hα : 1 < α) :
    Continuous (twoPower k l α) :=
  continuous_iff_continuousAt.mpr fun a => (twoPower_derivative hk hl hα a).continuousAt

theorem twoPower_order (hk : 0 < k) (hl : 0 < l) :
    (1-a)/(l:ℝ) < a/(k:ℝ) ↔ (k:ℝ)/(k+l) < a := by
  have K : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have L : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  rw [div_lt_div_iff₀ L K, div_lt_iff₀ (add_pos K L)]
  constructor <;> intro h <;> linarith

theorem twoPower_strict (hk : 0 < k) (hl : 0 < l) (hα : 1 < α) :
    StrictMonoOn (twoPower k l α) (Set.Icc ((k:ℝ)/(k+l)) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (twoPower_continuous hk hl hα).continuousOn ?_
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(twoPower_derivative hk hl hα x).deriv]
  exact mul_pos (by linarith) (sub_pos.mpr (Real.rpow_lt_rpow
    (div_pos (sub_pos.mpr hx.2) (Nat.cast_pos.mpr hl)).le
    ((twoPower_order hk hl).mpr hx.1) (sub_pos.mpr hα)))

theorem twoPower_uniform (hk : 0 < k) (hl : 0 < l) (α : ℝ) :
    twoPower k l α ((k:ℝ)/(k+l)) = Real.exp ((1-α)*Real.log ((k:ℝ)+l)) := by
  have K : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have L : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have S := add_pos K L
  have h₁ : (k:ℝ)/(k+l)/k = 1/((k:ℝ)+l) := by field_simp; ring
  have h₂ : (1-(k:ℝ)/(k+l))/l = 1/((k:ℝ)+l) := by field_simp; ring
  unfold twoPower
  rw [h₁, h₂, ← add_mul, equiprobablePower S]

theorem twoPower_top (hk : 0 < k) (l : ℕ) (hα : 1 < α) :
    twoPower k l α 1 = Real.exp ((1-α)*Real.log k) := by
  unfold twoPower
  rw [sub_self, zero_div, Real.zero_rpow (show α ≠ 0 by linarith),
    mul_zero, add_zero, equiprobablePower (Nat.cast_pos.mpr hk)]

theorem twoPower_range (hk : 0 < k) (hl : 0 < l) (hα : 1 < α)
    (ha : a ∈ Set.Ioo ((k:ℝ)/(k+l)) 1) (he : twoPower k l α a = Real.exp ((1-α)*h)) :
    Real.log k < h ∧ h < Real.log ((k:ℝ)+l) := by
  have hi := Set.Ioo_subset_Icc_self ha
  have h₀ := twoPower_strict hk hl hα ⟨le_rfl,hi.1.trans hi.2⟩ hi ha.1
  have h₁ := twoPower_strict hk hl hα hi ⟨hi.1.trans hi.2, le_rfl⟩ ha.2
  rw [he, twoPower_uniform hk hl] at h₀
  rw [he, twoPower_top hk l hα] at h₁
  exact ⟨(profileTargetStrict hα).lt_iff_lt.mp h₁,
    (profileTargetStrict hα).lt_iff_lt.mp h₀⟩

theorem twoPower_unique (hk : 0 < k) (hl : 0 < l) (hα : 1 < α)
    (lo : Real.log k < h) (hi : h < Real.log ((k:ℝ)+l)) :
    ∃! a : ℝ, a ∈ Set.Ioo ((k:ℝ)/(k+l)) 1 ∧
      twoPower k l α a = Real.exp ((1-α)*h) := by
  have K : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have L : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr : (k:ℝ)/(k+l) ≤ 1 := (div_le_iff₀ (add_pos K L)).mpr (by linarith)
  have hx : Real.exp ((1-α)*h) ∈ Set.Ioo (twoPower k l α ((k:ℝ)/(k+l))) (twoPower k l α 1) := by
    rw [Set.mem_Ioo, twoPower_uniform hk hl, twoPower_top hk l hα]
    exact ⟨profileTargetStrict hα hi, profileTargetStrict hα lo⟩
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hr (twoPower_continuous hk hl hα).continuousOn
    (Set.Ioo_subset_Icc_self hx)
  have ht : a ∈ Set.Ioo ((k:ℝ)/(k+l)) 1 :=
    ⟨ha.1.lt_of_ne fun h' => hx.1.ne ((congrArg (twoPower k l α) h').trans he),
     ha.2.lt_of_ne fun h' => hx.2.ne (he.symm.trans (congrArg (twoPower k l α) h'))⟩
  exact ⟨a, ⟨ht, he⟩, fun _ hb => (twoPower_strict hk hl hα).injOn
    (Set.Ioo_subset_Icc_self hb.1) ha (hb.2.trans he.symm)⟩

end Selection
