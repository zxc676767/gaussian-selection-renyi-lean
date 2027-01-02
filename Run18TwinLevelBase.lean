import Run18TwinRayResult
import Orbit11Strip
import Run18ScaleStrictResult

/-! Entropy along the signed binary profile, including the zero offset. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ}

theorem twinlevel18_shape (hk : 0 < k) (hm : 0 < m) : Orbit11Shape k 0 m (1/2) :=
  ⟨hk,hm,by norm_num,by norm_num⟩

def twinlevel18H (k m : ℕ) (α d : ℝ) :=
  log (orbit11Power k 0 m α (1/2) d) / (1-α)

theorem twinlevel18_reflect (k m : ℕ) (α d : ℝ) :
    twinlevel18H k m α d = twinlevel18H m k α (-d) := by
  rw [twinlevel18H,twinlevel18H,twinray18_power]

theorem twinlevel18_pos_right (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hd : 0 ≤ d) :
    0 < orbit11Power k 0 m α (1/2) d := by
  have H := twinlevel18_shape hk hm
  apply lt_of_lt_of_le _ ((H.power_strict ha).monotoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hd) hd)
  rw [H.power_zero]
  exact exp_pos _

theorem twinlevel18_pos (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (d : ℝ) :
    0 < orbit11Power k 0 m α (1/2) d := by
  rcases le_total 0 d with hd|hd
  · exact twinlevel18_pos_right hk hm ha hd
  rw [twinray18_power]
  exact twinlevel18_pos_right hm hk ha (neg_nonneg.mpr hd)

theorem twinlevel18_zero (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) :
    twinlevel18H k m α 0 = log ((k:ℝ)+m) := by
  rw [twinlevel18H,(twinlevel18_shape hk hm).power_zero,log_exp,Nat.cast_zero,add_zero,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha.ne)]

theorem twinlevel18_exp (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (d : ℝ) :
    exp ((1-α)*twinlevel18H k m α d) = orbit11Power k 0 m α (1/2) d := by
  rw [twinlevel18H,mul_div_cancel₀ _ (sub_ne_zero.mpr ha.ne),exp_log (twinlevel18_pos hk hm ha d)]

end Selection
