import Run18AnchorSlots

/-! Sign test including dimension three. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a : ℝ}

theorem anchor18_nonneg (ha : 1 < a) (hn : 2 ≤ n) :
    0 ≤ terminal18Delta n a ↔ relay18End n ≤ a := by
  rw [terminal18_height ha]
  constructor
  · intro hh
    have hw := (anchor18_win ha hn).1.mpr hh
    exact (hw.value ha).symm.trans (anchor18_costs ha hn).1
  intro he
  have ht := (anchor18_slots hn).mpr (Or.inr rfl)
  have hu := ht.bound ha
  rw [he,(anchor18_costs ha hn).2] at hu
  exact sub_nonneg.mpr hu

theorem anchor18_nonpos (ha : 1 < a) (hn : 2 ≤ n) :
    terminal18Delta n a ≤ 0 ↔ a ≤ relay18End n := by
  rcases lt_or_ge a (relay18End n) with hl|hl
  · have hd := lt_of_not_ge fun h => hl.not_le ((anchor18_nonneg ha hn).mp h)
    exact iff_of_true hd.le hl.le
  have hp := NeZero.pos n
  have hs := Nat.le_succ n
  have hw : orbit11UniformWidth n ∈ Icc 0 (orbit11UniformWidth n) :=
    ⟨relay18_width hp hs,le_rfl⟩
  have hh : log (n:ℝ) ∈ Icc 0 (log (↑(n+1):ℝ)) :=
    ⟨log_nonneg (by exact_mod_cast hp),log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hs)⟩
  have he := orbit12_level_side (k := n) true ha hh
  rw [(terminal18_height ha).mp hl] at he
  rw [←(anchor18_win ha hn).2,relay18End,← orbit12_cut_big hp hs hw ha,he]
  constructor
  · exact fun h => ⟨n+1,h,Nat.lt_succ_self n⟩
  rintro ⟨r,hr,hgt⟩
  have h₁ : n < r := hgt
  have h₂ := hr.1.2.1
  have hr' : r = n+1 := by omega
  rwa [hr'] at hr

theorem anchor18_signs (ha : 1 < a) (hn : 2 ≤ n) :
    (terminal18Delta n a < 0 ↔ a < relay18End n) ∧
    (terminal18Delta n a = 0 ↔ a = relay18End n) ∧
    (0 < terminal18Delta n a ↔ relay18End n < a) := by
  have h₁ := anchor18_nonpos ha hn
  have h₂ := anchor18_nonneg ha hn
  exact ⟨by rw [←not_le,h₂,not_le],
    le_antisymm_iff.trans ((and_congr h₁ h₂).trans le_antisymm_iff.symm),
    by rw [←not_le,h₁,not_le]⟩

end Selection
