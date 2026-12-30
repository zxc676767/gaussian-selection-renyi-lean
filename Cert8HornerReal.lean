import Cert8Poly
import Cert8Horner

/-! Soundness of the unsigned, offset Horner loop. -/
noncomputable section
namespace Selection
set_option exponentiation.threshold 2048

theorem cert8_den_x : 0 < cert8DenX := by decide +kernel

theorem cert8_div_nat (m : ℕ) {d : ℕ} (hd : 0 < d) :
    |(m:ℝ)/d - ((m/d:ℕ):ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have he : (d:ℝ)*((m/d:ℕ):ℝ)+((m%d:ℕ):ℝ) = m := by exact_mod_cast Nat.div_add_mod m d
  have h1 : ((m%d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt m hd
  rw [show (m:ℝ)/d - ((m/d:ℕ):ℝ) = ((m%d:ℕ):ℝ)/d by
    rw [sub_eq_iff_eq_add,div_eq_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [he]]
  rw [abs_of_nonneg (by positivity),div_le_iff₀ hp,one_mul]
  exact h1.le

theorem cert8_digit_eq (p : ℕ) :
    (cert8Head p:ℝ) = ((p%cert8Rad:ℕ):ℝ) - cert8Mid := by
  change ((↑(p%cert8Rad:ℕ) - (cert8Mid:ℤ):ℤ):ℝ) = _
  push_cast
  rfl

theorem cert8_floor_step {z : ℕ} (hz : z ≤ cert8DenX) (n v : ℕ) :
    |n*(cert8Mid:ℝ)+((z:ℝ)/cert8DenX)*((v:ℝ)-n*(cert8Mid:ℝ)) -
      (↑(((cert8DenX-z)*(n*cert8Mid)+z*v)/cert8DenX:ℕ):ℝ)| ≤ 1 := by
  have h := cert8_div_nat ((cert8DenX-z)*(n*cert8Mid)+z*v) cert8_den_x
  have hp := (Nat.cast_pos.mpr cert8_den_x : 0 < (cert8DenX:ℝ))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hz,Nat.cast_mul,Nat.cast_mul] at h
  convert h using 3
  field_simp
  ring

theorem cert8_horner_error {z : ℕ} (hz : z ≤ cert8DenX) (p n : ℕ) :
    |cert8Val (cert8DigitsUp p n) ((z:ℝ)/cert8DenX) -
      ((cert8Horner p z n:ℝ) - n*(cert8Mid:ℝ))| ≤ n := by
  induction n generalizing p with
  | zero => simp [cert8DigitsUp,cert8Horner,cert8Val,cert8Power]
  | succ n ih =>
    let t : ℝ := (z:ℝ)/cert8DenX
    let v := cert8Horner (p/cert8Rad) z n
    have ht : 0 ≤ t := by unfold t;positivity
    have hu : t ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr cert8_den_x)).mpr (Nat.cast_le.mpr hz)
    have he := ih (p/cert8Rad)
    have hb := cert8_floor_step hz n v
    rw [abs_le] at he hb
    have h1 := mul_le_mul_of_nonneg_left he.1 ht
    have h2 := mul_le_mul_of_nonneg_left he.2 ht
    have h3 := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hu
    unfold v at hb
    unfold t at h1 h2 h3
    rw [cert8DigitsUp,cert8_val_cons,cert8_digit_eq,cert8Horner,Nat.cast_add,Nat.cast_succ,
      abs_le]
    constructor <;> linarith only [h1,h2,h3,hb]

theorem cert8_h_error {z : ℕ} (hz : z ≤ cert8DenX) (p : ℕ) :
    |cert8Val (cert8Local p) ((z:ℝ)/cert8DenX)-(cert8H p z:ℝ)| ≤ 39 := by
  rw [cert8Local,cert8_digits_up,cert8H]
  push_cast
  simpa using cert8_horner_error hz p 39

end Selection
