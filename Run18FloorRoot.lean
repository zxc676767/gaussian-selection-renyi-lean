import Run18FloorCross

noncomputable section
open Real Set
namespace Selection

def floor18Z : ℝ := Classical.choose floor18_crossing

theorem floor18_root : 1 < floor18Z ∧ floor18Z < 6 ∧ floor18G floor18Z = 0 := by
  obtain ⟨h,h'⟩ := Classical.choose_spec floor18_crossing
  exact ⟨h.1,h.2,h'⟩

theorem floor18_z_pos : 0 < floor18Z := zero_lt_one.trans floor18_root.1

theorem floor18_negative {x : ℝ} (hx : 0 < x) (hz : x < floor18Z) :
    floor18G x < 0 := by
  rcases le_total x 1 with h|h
  · exact (floor18_left (left_mem_Icc.mpr zero_le_one) ⟨hx.le,h⟩ hx).trans_eq floor18_zero
  exact (floor18_right h floor18_root.1.le hz).trans_eq floor18_root.2.2

theorem floor18_positive {x : ℝ} (hz : floor18Z < x) : 0 < floor18G x :=
  floor18_root.2.2.symm.trans_lt
    (floor18_right floor18_root.1.le (floor18_root.1.trans hz).le hz)

theorem floor18_unique {x : ℝ} (hx : 0 < x) :
    exp (x/2) = 1+x ↔ x = floor18Z := by
  rw [← exp_log (show 0 < 1+x by positivity),Real.exp_eq_exp,←sub_eq_zero]
  change floor18G x = 0 ↔ _
  constructor
  · intro h
    rcases lt_trichotomy x floor18Z with hl|ht|hu
    · exact ((floor18_negative hx hl).ne h).elim
    · exact ht
    exact ((floor18_positive hu).ne' h).elim
  rintro rfl
  exact floor18_root.2.2

end Selection
