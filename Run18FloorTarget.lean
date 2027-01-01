import Run18FloorAll
import Run18FloorMesh
import Run18FloorRoot

noncomputable section
open Real Set
namespace Selection

def floor18V (n : ℕ) (b h : ℝ) :=
  min (floor18U n b) (max (floor18T b h) floor18Z)

structure Floor18Case {n : ℕ} [NeZero n] (b h : ℝ) (p : Fin n → ℝ) : Prop where
  pos : 0 < b
  high : log 2 < h
  opt : Orbit11Opt false (1+b) h p

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem Floor18Case.dimension (s : Floor18Case b h p) :
    h ≤ log (positiveSupport p).card ∧ 2 < (positiveSupport p).card ∧
      h ≤ log n ∧ floor18T b h ≤ floor18U n b := by
  have ha : 1 < 1+b := by linarith only [s.pos]
  have ht := s.opt.2.1.symm.trans_le (entropy_le_log_support s.opt.1 ha)
  have hl := s.opt.2.1.symm.trans_le (entropy_le_log s.opt.1 ha)
  exact ⟨ht,floor18_big s.high ht,hl,
    mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) s.pos.le)⟩

theorem Floor18Case.location (s : Floor18Case b h p) :
    0 < floor18S p b ∧
    floor18T b h - 2*b*log 2 ≤ floor18S p b ∧ floor18S p b ≤ floor18U n b := by
  obtain ⟨hl,hr,_⟩ := s.dimension
  have hm : 1 < (positiveSupport p).card := by omega
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) s.pos
  have hc : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
  obtain ⟨hx,hy⟩ := floor18_mesh hm s.pos
  exact ⟨floor18_u_pos (by omega : 1 < (positiveSupport p).card-1) s.pos,
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hl hp.le) _).trans hx,
    hy.trans (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hc)) hp.le)⟩

theorem Floor18Case.target (s : Floor18Case b h p) :
    ∃ r : ℕ, r = ⌈exp (floor18V n b h / (2*b))⌉₊ ∧ 2 < r ∧ r ≤ n ∧ h ≤ log r ∧
      floor18V n b h - 2*b*log 2 ≤ floor18U (r-1) b ∧
      floor18U (r-1) b ≤ floor18V n b h :=
  floor18_round s.pos s.high (NeZero.pos n)
    (le_min s.dimension.2.2.2 (le_max_left _ _)) (min_le_left _ _)

end Selection
