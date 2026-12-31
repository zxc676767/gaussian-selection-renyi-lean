import Cert8Phase
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer complex rotation rounds each component towards negative
infinity. In particular the bound covers the negative quadrants too. -/
noncomputable section
namespace Selection

def cert8Rotation : ℂ := ⟨cert8A,cert8Bsin⟩
def cert8Point (n : ℕ) : ℂ := ⟨(cert8Phase n).1,(cert8Phase n).2⟩

theorem cert8_rotation : ‖cert8Rotation‖ ≤ cert8Den := by
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change (cert8A:ℝ)*cert8A + (cert8Bsin:ℝ)*cert8Bsin ≤ (cert8Den:ℝ)^2
  rw [← sq,← sq]
  exact_mod_cast cert8_unit

theorem cert8_norm_box (z : ℂ) {a b : ℝ}
    (hr : 0 ≤ z.re) (hr' : z.re ≤ a) (hi : 0 ≤ z.im) (hi' : z.im ≤ b) :
    ‖z‖ ≤ a+b := by
  have ha := hr.trans hr'
  have hb := hi.trans hi'
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [pow_le_pow_left₀ hr hr' 2,pow_le_pow_left₀ hi hi' 2,mul_nonneg ha hb]

theorem cert8_rem (x : ℤ) :
    0 ≤ (x:ℝ)-cert8Den*↑(x/(cert8Den:ℤ)) ∧
    (x:ℝ)-cert8Den*↑(x/(cert8Den:ℤ)) ≤ cert8Den := by
  have hd : 0 < (cert8Den:ℤ) := Int.ofNat_pos.mpr cert8_den_pos
  have he : x-(cert8Den:ℤ)*(x/(cert8Den:ℤ)) = x%(cert8Den:ℤ) :=
    sub_eq_of_eq_add (Int.emod_add_ediv x cert8Den).symm
  have h : 0 ≤ x-(cert8Den:ℤ)*(x/(cert8Den:ℤ)) ∧
      x-(cert8Den:ℤ)*(x/(cert8Den:ℤ)) ≤ cert8Den := by
    rw [he]
    exact ⟨Int.emod_nonneg _ hd.ne', (Int.emod_lt_of_pos _ hd).le⟩
  exact_mod_cast h

theorem cert8_round (n : ℕ) :
    ‖cert8Point n*cert8Rotation - (cert8Den:ℂ)*cert8Point (n+1)‖ ≤
    (cert8Den:ℝ)+cert8Den := by
  have hr := cert8_rem ((cert8Phase n).1*cert8A-(cert8Phase n).2*cert8Bsin)
  have hi := cert8_rem ((cert8Phase n).1*cert8Bsin+(cert8Phase n).2*cert8A)
  push_cast at hr hi
  apply cert8_norm_box <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,add_zero,cert8Rotation,cert8Point,cert8Phase] <;>
    first | exact hr.1 | exact hr.2 | exact hi.1 | exact hi.2

end Selection
