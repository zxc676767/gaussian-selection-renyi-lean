import Cert8Cross
import Cert8Exp

/-! Enclosing the only remaining exponential by directed arithmetic. -/
open Finset Real
namespace Selection

def cert8Around (a : Cert8Box) (e : ℤ) : Cert8Box := (a.1-e,a.2+e)

theorem Cert8In.around {a : Cert8Box} {x y : ℝ} (ha : Cert8In a x)
    {e : ℤ} (h : |y-x| * (cert8DenX:ℝ) ≤ e) : Cert8In (cert8Around a e) y := by
  rw [show |y-x| * (cert8DenX:ℝ) = |(y-x)*cert8DenX| by rw [abs_mul,abs_of_pos cert8_denpos],
    abs_le] at h
  simp only [Cert8In,cert8Around,Int.cast_sub,Int.cast_add]
  constructor <;> linarith only [ha.1,ha.2,h]

def cert8BoxExp (a : Cert8Box) : Cert8Box :=
  cert8Around (cert8BoxPow (∑ m ∈ range 96,
    cert8BoxMul (cert8BoxPow (cert8BoxMul a (cert8BoxRat 1 32)) m)
      (cert8BoxRat 1 m.factorial)) 32) 1

theorem Cert8In.exp {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) (hx : |x| ≤ 32) :
    Cert8In (cert8BoxExp a) (Real.exp x) := by
  apply Cert8In.around (x := cert8Exp x)
  · apply Cert8In.pow
    unfold cert8Taylor
    apply cert8_box_sum
    intro m _
    have h : Cert8In (cert8BoxMul a (cert8BoxRat 1 32)) (x/32) := by
      simpa [div_eq_mul_inv] using ha.mul (cert8_box_rat 1 32 (by norm_num))
    have hf := cert8_box_rat 1 m.factorial (Int.ofNat_pos.mpr (Nat.factorial_pos _))
    simpa [div_eq_mul_inv] using (h.pow m).mul hf
  exact (mul_le_mul_of_nonneg_right (cert8_exp hx) cert8_denpos.le).trans
    (by norm_num [cert8DenX])

end Selection
