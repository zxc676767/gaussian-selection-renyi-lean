import Run18FloorExceptional
import Run18FloorStep
import Run18FloorDerivative

/-! A finite strict test ruling out P, including ties. -/
noncomputable section
open Real Set
namespace Selection

theorem floor18_small_end {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b h : ℝ}
    (s : Floor18Case b h p) (hp : smallEnd p) :
    floor18S p b ≤ floor18T b h := by
  have hr := s.dimension.2.1
  have he := smallEnd_support (show 1 < 1+b by linarith only [s.pos]) s.opt.1 s.opt.2.1 hp
  have hc : (↑((positiveSupport p).card-1 : ℕ) : ℝ) < exp h :=
    Nat.lt_ceil.mp (by rw [←he];omega)
  exact mul_le_mul_of_nonneg_left
    ((log_lt_iff_lt_exp (Nat.cast_pos.mpr (by omega))).mpr hc).le
    (mul_pos (by norm_num) s.pos).le

theorem floor18_witness {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b h : ℝ}
    (s : Floor18Case b h p) (ht : floor18T b h < floor18Z)
    (hn : floor18Z ≤ floor18U n b) (hd : 2*b*log 2 < floor18Z)
    (ha : 0 < floor18A (floor18T b h)-b*log 2)
    (hc : floor18A (floor18T b h)*floor18F (floor18Z-2*b*log 2) + 10*√b <
      (floor18A (floor18T b h)-b*log 2)*floor18F (floor18T b h)) :
    ¬smallEnd p := by
  intro hp
  have hl := floor18_small_end s hp
  have hr := s.location.1
  have he : floor18V n b h = floor18Z := by
    rw [floor18V,max_eq_right ht.le,min_eq_right hn]
  obtain ⟨hw,hw',_,hh⟩ := s.step
  rw [he] at hw hw'
  have hm := floor18_f_left.antitoneOn ⟨hr,hl.trans ht.le⟩ ⟨hr.trans_le hl,ht.le⟩ hl
  have hu := floor18_f_left.antitoneOn ⟨sub_pos.mpr hd,hw.trans hw'⟩
    ⟨(sub_pos.mpr hd).trans_le hw,hw'⟩ hw
  exact hc.not_le (((mul_le_mul_of_nonneg_left hm ha.le).trans hh).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu
      (floor18_a_pos (hr.trans_le hl)).le) _))

end Selection
