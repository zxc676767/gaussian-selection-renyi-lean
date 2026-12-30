import Cert8Box

/-! Product enumeration at the four corners, valid without sign
restrictions on either operand. -/
namespace Selection

def cert8BoxMul (a b : Cert8Box) : Cert8Box :=
  cert8BoxDiv (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)))
    (max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2))) cert8DenX

theorem cert8_edge {l u a b x : ℝ} (hx : a ≤ x) (hy : x ≤ b) (r : ℝ)
    (ha : l ≤ r*a ∧ r*a ≤ u) (hb : l ≤ r*b ∧ r*b ≤ u) :
    l ≤ r*x ∧ r*x ≤ u := by
  rcases le_total 0 r with h|h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left hx h),
      (mul_le_mul_of_nonneg_left hy h).trans hb.2⟩
  exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left hy h),(mul_le_mul_of_nonpos_left hx h).trans ha.2⟩

theorem cert8_corner {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  rw [mul_comm x y]
  apply cert8_edge ha hb y
  · rw [mul_comm y a]
    apply cert8_edge hc hd a
    · exact ⟨(min_le_left ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_left ..)⟩
    exact ⟨(min_le_left ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_left ..)⟩
  rw [mul_comm y b]
  apply cert8_edge hc hd b
  · exact ⟨(min_le_right ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_right ..)⟩
  exact ⟨(min_le_right ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_right ..)⟩

theorem Cert8In.mul {a b : Cert8Box} {x y : ℝ}
    (ha : Cert8In a x) (hb : Cert8In b y) : Cert8In (cert8BoxMul a b) (x*y) := by
  have h := cert8_corner ha.1 ha.2 hb.1 hb.2
  rw [show x*cert8DenX*(y*cert8DenX) = x*y*cert8DenX*(↑(cert8DenX:ℤ):ℝ) by
    push_cast; ring] at h
  apply cert8_box_div (by norm_num [cert8DenX] : (0:ℤ) < cert8DenX)
  · simpa only [Int.cast_min,Int.cast_mul] using h.1
  simpa only [Int.cast_max,Int.cast_mul] using h.2

def cert8BoxPow (a : Cert8Box) : ℕ → Cert8Box
  | 0 => cert8BoxConst 1
  | n+1 => cert8BoxMul (cert8BoxPow a n) a

theorem Cert8In.pow {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) (n : ℕ) :
    Cert8In (cert8BoxPow a n) (x^n) := by
  induction n with
  | zero => simpa [cert8BoxPow] using cert8_box_const 1
  | succ n ih => rw [cert8BoxPow,pow_succ];exact ih.mul ha

end Selection
