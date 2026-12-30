import Cert8Horner
import Cert8Atlas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lookup on the integer lattice with saturation at the final endpoint. -/
namespace Selection

def cert8Code (x : ℤ) := (32*x + 736*(cert8DenX:ℤ)).toNat
def cert8Cell (x : ℤ) := min (cert8Code x/cert8DenX) 1471
def cert8Part (x : ℤ) := cert8Code x-cert8Cell x*cert8DenX
def cert8OmegaInt (x : ℤ) := cert8H (cert8Atlas (cert8Cell x)) (cert8Part x)

theorem cert8_cell_lt (x : ℤ) : cert8Cell x < 1472 :=
  Nat.lt_succ_of_le (min_le_right ..)

theorem cert8_split {x : ℤ} (hx : |x| ≤ 23*(cert8DenX:ℤ)) :
    cert8Part x ≤ cert8DenX ∧
      (↑(cert8Part x):ℤ) + cert8Cell x * (cert8DenX:ℤ) = 32*x + 736*(cert8DenX:ℤ) := by
  have h0 : 0 ≤ 32*x+736*(cert8DenX:ℤ) := by linarith only [(abs_le.mp hx).1]
  have h1 : cert8Code x ≤ 1472*cert8DenX := by
    apply Int.ofNat_le.mp
    rw [cert8Code,Int.toNat_of_nonneg h0]
    push_cast
    linarith only [(abs_le.mp hx).2]
  have h2 : cert8Cell x*cert8DenX ≤ cert8Code x :=
    (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)
  constructor
  · rw [cert8Part,cert8Cell]
    rcases le_total (cert8Code x/cert8DenX) 1471 with h|h
    · rw [min_eq_left h,mul_comm _ cert8DenX,← Nat.mod_eq_sub_mul_div]
      exact (Nat.mod_lt _ (by decide +kernel : 0 < cert8DenX)).le
    rw [min_eq_right h]
    omega
  rw [cert8Part,Nat.cast_sub h2,Nat.cast_mul,sub_add_cancel,cert8Code,Int.toNat_of_nonneg h0]

theorem cert8_lookup_real {x : ℤ} (hx : |x| ≤ 23*(cert8DenX:ℤ)) :
    (x:ℝ)/cert8DenX = (((cert8Cell x:ℝ)-736)+(cert8Part x:ℝ)/cert8DenX)/32 := by
  have ht : (cert8Part x:ℝ)+cert8Cell x*(cert8DenX:ℝ) = 32*(x:ℝ)+736*(cert8DenX:ℝ) :=
    by exact_mod_cast (cert8_split hx).2
  have hd := (Nat.cast_pos.mpr (by decide +kernel : 0 < cert8DenX) : 0 < (cert8DenX:ℝ))
  rw [eq_div_iff (by norm_num : (32:ℝ) ≠ 0),div_mul_eq_mul_div,div_eq_iff hd.ne',
    add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [ht]

end Selection
