import Cert8Inv
import Cert8Ratio
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The following interval computations use only field operations
and natural powers at the endpoints. They apply also at zero, with
a positive exponent for the rational-power step. -/
noncomputable section
open Real
namespace Selection

def cert8Omega (x : ℝ) : ℝ := (cert8Inv 2400 x)⁻¹
def cert8Phi (x : ℝ) : ℝ := cert8Inv 2400 x/(cert8Inv 2400 x+cert8Inv 2400 (-x))

theorem cert8_omega {x : ℝ} (hx : |x| ≤ 23) :
    |gaussianOmega x - cert8Omega x| ≤ 1/10^110 :=
  (cert8_inv_stable hx (cert8_inv_error hx)).2

theorem cert8_phi {x : ℝ} (hx : |x| ≤ 23) :
    |gaussianPhi x - cert8Phi x| ≤ 1/10^110 :=
  cert8_phi_stable hx (cert8_inv_error hx) (cert8_inv_error (by rwa [abs_neg]))

theorem cert8_enclose {a b x : ℝ} (ha : -23 ≤ a) (hb : b ≤ 23)
    (hl : a ≤ x) (hr : x ≤ b) :
    cert8Omega b-1/10^110 ≤ gaussianOmega x ∧ gaussianOmega x ≤ cert8Omega a+1/10^110 ∧
    cert8Phi a-1/10^110 ≤ gaussianPhi x ∧ gaussianPhi x ≤ cert8Phi b+1/10^110 := by
  have h1 := abs_le.mpr (show -23 ≤ a ∧ a ≤ 23 from ⟨ha,hl.trans (hr.trans hb)⟩)
  have h2 := abs_le.mpr (show -23 ≤ b ∧ b ≤ 23 from ⟨(ha.trans hl).trans hr,hb⟩)
  refine ⟨?_,?_,?_,?_⟩
  · exact le_trans (by linarith only [(abs_le.mp (cert8_omega h2)).1])
      (gaussianOmega_strictAnti.antitone hr)
  · exact (gaussianOmega_strictAnti.antitone hl).trans
      (by linarith only [(abs_le.mp (cert8_omega h1)).2])
  · exact le_trans (by linarith only [(abs_le.mp (cert8_phi h1)).1])
      (gaussianPhi_mono hl)
  exact (gaussianPhi_mono hr).trans (by linarith only [(abs_le.mp (cert8_phi h2)).2])

theorem cert8_power {x l u : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hn : 0 < n) (ha : l^n ≤ x^m) (hb : x^m ≤ u^n) :
    l ≤ x^((m:ℝ)/n) ∧ x^((m:ℝ)/n) ≤ u := by
  have h : (x^((m:ℝ)/n))^n = x^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne', Real.rpow_natCast]
  have he := Real.rpow_nonneg hx ((m:ℝ)/n)
  rw [← h] at ha hb
  exact ⟨le_of_pow_le_pow_left₀ hn.ne' he ha,le_of_pow_le_pow_left₀ hn.ne' hu hb⟩

end Selection
