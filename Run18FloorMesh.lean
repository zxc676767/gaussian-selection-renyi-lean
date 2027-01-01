import Run18FloorPower

/-! A logarithmic support grid with one-sided rounding at both ends. -/
noncomputable section
open Real Set
namespace Selection

variable {b h v : ℝ} {r n : ℕ}

theorem floor18_big (hh : log 2 < h) (hl : h ≤ log r) : 2 < r := by
  have hv := (log_pos_iff (Nat.cast_nonneg r)).mp
    (((log_pos (by norm_num : (1:ℝ) < 2)).trans hh).trans_le hl)
  have hu : (2:ℝ) < r := (log_lt_log_iff (by norm_num)
    (zero_lt_one.trans hv)).mp (hh.trans_le hl)
  exact_mod_cast hu

theorem floor18_mesh (hr : 1 < r) (hb : 0 < b) :
    floor18U r b - 2*b*log 2 ≤ floor18U (r-1) b ∧
    floor18U (r-1) b ≤ floor18U r b := by
  have hx : 0 < (↑(r-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (r:ℝ) ≤ 2*↑(r-1 : ℕ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  have ht := log_le_log (Nat.cast_pos.mpr (by omega : 0 < r)) h2
  rw [log_mul (by norm_num) hx.ne'] at ht
  have hp : 0 ≤ 2*b := by positivity
  unfold floor18U
  rw [←mul_sub]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [ht]) hp,
    mul_le_mul_of_nonneg_left (log_le_log hx (by exact_mod_cast Nat.sub_le r 1)) hp⟩

theorem floor18_round (hb : 0 < b) (hh : log 2 < h) (hn : 0 < n)
    (hl : floor18T b h ≤ v) (hu : v ≤ floor18U n b) :
    ∃ r : ℕ, r = ⌈exp (v/(2*b))⌉₊ ∧ 2 < r ∧ r ≤ n ∧ h ≤ log r ∧
      v - 2*b*log 2 ≤ floor18U (r-1) b ∧ floor18U (r-1) b ≤ v := by
  have hp : 0 < 2*b := by positivity
  let t := v/(2*b)
  let r := ⌈exp t⌉₊
  have ht : h ≤ t := (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hl)
  have hg : t ≤ log n := (div_le_iff₀ hp).mpr (by rw [mul_comm];exact hu)
  have hrn : r ≤ n := Nat.ceil_le.mpr ((le_log_iff_exp_le (Nat.cast_pos.mpr hn)).mp hg)
  have hq : exp t ≤ r := Nat.le_ceil _
  have hr : 0 < (r:ℝ) := (exp_pos t).trans_le hq
  have hy := (le_log_iff_exp_le hr).mpr hq
  have hx := ht.trans hy
  have hr' := floor18_big hh hx
  refine ⟨r,rfl,hr',hrn,hx,?_,?_⟩
  · have hs : v ≤ floor18U r b := by
      rw [floor18U,mul_comm]
      exact (div_le_iff₀ hp).mp hy
    exact (sub_le_sub_right hs _).trans (floor18_mesh (by omega : 1 < r) hb).1
  have hl' : (↑(r-1 : ℕ) : ℝ) < exp t :=
    Nat.lt_ceil.mp (show r-1 < ⌈exp t⌉₊ by change r-1 < r;omega)
  have hm : 0 < (↑(r-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht' : log (↑(r-1 : ℕ) : ℝ) ≤ t := ((log_lt_iff_lt_exp hm).mpr hl').le
  rw [floor18U,mul_comm]
  exact (le_div_iff₀ hp).mp ht'

end Selection
