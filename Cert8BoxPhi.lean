import Cert8BoxOmega

/-! Directed CDF enclosures from the score at opposite arguments.
The lower denominator is allowed to be inconclusive. -/
namespace Selection

def cert8BoxPhi (a : Cert8Box) : Cert8Box :=
  let r := cert8BoxOmega a
  let s := cert8BoxOmega (cert8BoxSub 0 a)
  (max 0 (s.1*cert8DenX/(r.2+s.2)),
   if 0 < r.1+s.1 then s.2*cert8DenX/(r.1+s.1)+1 else cert8DenX)

theorem cert8_cross_phi (x : ℝ) :
    gaussianPhi x * (gaussianOmega x + gaussianOmega (-x)) = gaussianOmega (-x) := by
  have he : gaussianPhi x * gaussianOmega x = gaussianPhi (-x) * gaussianOmega (-x) := by
    rw [gaussianPhi_mul_omega,gaussianPhi_mul_omega,triad_pdf_even]
  rw [mul_add,he,← add_mul,add_comm (gaussianPhi (-x)),triad_phi_add_neg,one_mul]

theorem cert8_phi_pair {x : ℝ} {r s : Cert8Box}
    (hr : Cert8In r (gaussianOmega x)) (hs : Cert8In s (gaussianOmega (-x))) :
    Cert8In (max 0 (s.1*cert8DenX/(r.2+s.2)),
      if 0 < r.1+s.1 then s.2*cert8DenX/(r.1+s.1)+1 else cert8DenX) (gaussianPhi x) := by
  have hp := gaussianPhi_pos x
  have hd := cert8_denpos
  have he := congrArg (fun t => t*(cert8DenX:ℝ)^2) (cert8_cross_phi x)
  dsimp only at he
  have hl : (0:ℝ) < (↑(r.2+s.2:ℤ):ℝ) := by
    rw [Int.cast_add]
    exact lt_of_lt_of_le (add_pos (mul_pos (gaussianOmega_pos x) hd)
      (mul_pos (gaussianOmega_pos (-x)) hd)) (add_le_add hr.2 hs.2)
  constructor
  · rw [Int.cast_max,Int.cast_zero]
    apply max_le (mul_pos hp hd).le
    apply le_of_mul_le_mul_right _ hl
    apply (cert8_div_mod (s.1*cert8DenX) _ (Int.cast_pos.mp hl)).1.trans
    push_cast
    have hu := mul_le_mul_of_nonneg_left (add_le_add hr.2 hs.2) (mul_pos hp hd).le
    linarith only [hu,he,mul_le_mul_of_nonneg_right hs.1 hd.le]
  change _ ≤ (↑(if 0 < r.1+s.1 then s.2*cert8DenX/(r.1+s.1)+1 else (cert8DenX:ℤ)):ℝ)
  split
  next h =>
    rw [Int.cast_add,Int.cast_one]
    apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr h : (0:ℝ) < (↑(r.1+s.1:ℤ):ℝ))
    apply le_trans _ (cert8_div_mod (s.2*cert8DenX) _ h).2
    push_cast
    have hu := mul_le_mul_of_nonneg_left (add_le_add hr.1 hs.1) (mul_pos hp hd).le
    linarith only [hu,he,mul_le_mul_of_nonneg_right hs.2 hd.le]
  push_cast
  exact mul_le_of_le_one_left hd.le (gaussianPhi_le_one _)

theorem Cert8In.phi {x : ℝ} {a : Cert8Box} (ha : Cert8In a x) :
    Cert8In (cert8BoxPhi a) (gaussianPhi x) := by
  have h := (cert8_box_zero.sub ha).omega
  rw [zero_sub] at h
  exact cert8_phi_pair ha.omega h

end Selection
