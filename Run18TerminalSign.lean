import Run18TerminalBase

/-! The two weak comparisons give all three signs, including equality.
The hypothesis on dimension removes the third-label exception. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a : ℝ}

theorem terminal18_added (ha : 1 < a) (hn : 3 ≤ n) :
    terminal18Delta n a ≤ 0 ↔ List12Win (n+1) a (log n) (n+1) := by
  have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [terminal18Delta,sub_nonpos,← list12_size_iff ha,
    list12_next ha hn hl le_rfl,terminal18_old ha]
  constructor
  · exact fun h => Or.inr ⟨rfl,h⟩
  rintro (⟨hw,_⟩|⟨_,hh⟩)
  · exact False.elim ((Nat.lt_succ_self n).not_le ((list12_size_iff ha).mp hw).1.2.1)
  exact hh

theorem terminal18_nonpos (ha : 1 < a) (hn : 3 ≤ n) :
    terminal18Delta n a ≤ 0 ↔ a ≤ relay18End n := by
  rcases lt_or_ge a (relay18End n) with hl|hl
  · have hd := lt_of_not_ge fun h => hl.not_le ((terminal18_nonneg ha hn).mp h)
    exact iff_of_true hd.le hl.le
  have hp := NeZero.pos n
  have hs := Nat.le_succ n
  have hw : orbit11UniformWidth n ∈ Icc 0 (orbit11UniformWidth n) :=
    ⟨relay18_width hp hs,le_rfl⟩
  have hh : log (n:ℝ) ∈ Icc 0 (log (↑(n+1):ℝ)) :=
    ⟨log_nonneg (by exact_mod_cast hp),log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hs)⟩
  have he := orbit12_level_side (k := n) true ha hh
  rw [(terminal18_height ha).mp hl] at he
  rw [terminal18_added ha hn,relay18End,← orbit12_cut_big hp hs hw ha,he]
  constructor
  · exact fun h => ⟨n+1,h,Nat.lt_succ_self n⟩
  rintro ⟨r,hr,hgt⟩
  have h₁ : n < r := hgt
  have h₂ := hr.1.2.1
  have hr' : r = n+1 := by omega
  rwa [hr'] at hr

theorem terminal18_signs (ha : 1 < a) (hn : 3 ≤ n) :
    (terminal18Delta n a < 0 ↔ a < relay18End n) ∧
    (terminal18Delta n a = 0 ↔ a = relay18End n) ∧
    (0 < terminal18Delta n a ↔ relay18End n < a) := by
  have h₁ := terminal18_nonpos ha hn
  have h₂ := terminal18_nonneg ha hn
  exact ⟨by rw [←not_le,h₂,not_le],
    le_antisymm_iff.trans ((and_congr h₁ h₂).trans le_antisymm_iff.symm),
    by rw [←not_le,h₁,not_le]⟩

end Selection
