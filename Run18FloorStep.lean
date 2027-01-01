import Run18FloorTarget

noncomputable section
open Real Set
namespace Selection

def floor18W (n : ℕ) (b h : ℝ) :=
  floor18U (⌈exp (floor18V n b h / (2*b))⌉₊ - 1) b

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem Floor18Case.step (s : Floor18Case b h p) :
    floor18V n b h - 2*b*log 2 ≤ floor18W n b h ∧
    floor18W n b h ≤ floor18V n b h ∧
    √b * gaussianWidth p ≤
      floor18A (floor18T b h)*floor18F (floor18W n b h) + 5*√b ∧
    (floor18A (floor18T b h)-b*log 2)*floor18F (floor18S p b) ≤
      floor18A (floor18T b h)*floor18F (floor18W n b h) + 10*√b := by
  obtain ⟨r,he,hr,hn,hh,hl,hu⟩ := s.target
  have hw : floor18W n b h = floor18U (r-1) b := by rw [floor18W,he]
  rw [hw]
  exact ⟨hl,hu,floor18_upper s.pos s.opt hr hn
      ((log_pos (by norm_num : (1:ℝ) < 2)).trans s.high) hh,
    floor18_test s.pos s.opt s.high hn hh⟩

end Selection
