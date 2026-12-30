import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single exact certificate on the closed interval, in z = 1-w.
Every adjacent pair of nonconstant terms is nonnegative there. -/
noncomputable section
namespace SharpGap

def lowerT (w : ℝ) : ℝ := 7/6 + (13/30)*w^2
def upperU (w : ℝ) := lowerT w + 233/100

def margin (w T U : ℝ) :=
  T * (60+6*(w*T)+(w*T)^2) * (60+24*((1-w)*U)+3*((1-w)*U)^2) -
  U * (60-6*((1-w)*U)+((1-w)*U)^2) * (60-24*(w*T)+3*(w*T)^2)

def paired (z : ℝ) : ℝ :=
  62467200000 +
  z^1 * (2211931670400 - 197896310352*z) +
  z^3 * (4564830460992 - 3565505720820*z) +
  z^5 * (3856558090580 - 2897334826685*z) +
  z^7 * (1598084942142 - 692499891317*z) +
  z^9 * (205856087840 - 48267738480*z) +
  z^11 * (6654713000 - 665471300*z)

set_option maxHeartbeats 1800000 in
theorem margin_identity (w : ℝ) :
    2700000000 * margin w (lowerT w) (upperU w) = paired (1-w) := by
  unfold margin upperU lowerT paired
  ring

theorem paired_pos {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : 0 < paired z := by
  have h1 : 0 < (2211931670400:ℝ) - 197896310352*z := by linarith
  have h3 : 0 < (4564830460992:ℝ) - 3565505720820*z := by linarith
  have h5 : 0 < (3856558090580:ℝ) - 2897334826685*z := by linarith
  have h7 : 0 < (1598084942142:ℝ) - 692499891317*z := by linarith
  have h9 : 0 < (205856087840:ℝ) - 48267738480*z := by linarith
  have h11 : 0 < (6654713000:ℝ) - 665471300*z := by linarith
  unfold paired
  positivity

theorem margin_pos {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 < margin w (lowerT w) (upperU w) := by
  have hp := paired_pos (sub_nonneg.mpr hw') (sub_le_self 1 hw)
  linarith [margin_identity w]

end SharpGap
