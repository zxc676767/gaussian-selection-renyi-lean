import Run18SecantExtend

/-! Bound the true slope by two longer comparison secants. Errors at the shifted endpoints are divided only by the chosen shift. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

theorem sec18_bounds (h : x < y) (hd : 0 < δ)
    (hb : ∀ a b c, x-δ ≤ a → a < b → b < c → c ≤ y+δ →
      sec18S V b c - sec18S V a b ≤ D*(c-a))
    (hv : ∀ t ∈ Icc (x-δ) (y+δ), V t ≤ U t) :
    sec18S U x (y+δ) - (U (y+δ)-V (y+δ))/δ - D*δ ≤ sec18S V x y ∧
    sec18S V x y ≤ sec18S U (x-δ) y + (U (x-δ)-V (x-δ))/δ + D*δ := by
  have hl := sub_lt_self x hd
  have hr := lt_add_of_pos_right y hd
  have he := (hl.trans h).trans hr
  constructor
  · have hc := (sec18_extend h hr (hb x y (y+δ) hl.le h hr le_rfl)).1
    have hg := sub_nonneg.mpr (hv _ (right_mem_Icc.mpr he.le))
    have ht := sec18_below hd (show δ ≤ y+δ-x by linarith only [h]) (div_nonneg hg hd.le)
      (hv _ ⟨hl.le,(h.trans hr).le⟩) (div_mul_cancel₀ _ hd.ne').ge
    rw [add_sub_cancel_left] at hc
    exact (sub_le_sub ht le_rfl).trans hc
  have hc := (sec18_extend hl h (hb (x-δ) x y le_rfl hl h hr.le)).2
  have hg := sub_nonneg.mpr (hv _ (left_mem_Icc.mpr he.le))
  have ht := sec18_above hd (show δ ≤ y-(x-δ) by linarith only [h]) (div_nonneg hg hd.le)
    (div_mul_cancel₀ _ hd.ne').ge (hv _ ⟨(hl.trans h).le,hr.le⟩)
  rw [sub_sub_cancel] at hc
  exact hc.trans (add_le_add ht le_rfl)

end Selection
