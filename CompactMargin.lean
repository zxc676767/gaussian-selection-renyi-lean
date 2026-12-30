import SharpOuter
import Mathlib.Tactic.GCongr

/-! Exact polynomial margin for a short span.  The parameter z is
the excess of the model upper secant rate over 9/8. -/
noncomputable section
open Real
namespace SharpGap

def compactDebit (d z : ℝ) : ℝ :=
  3163591311360000*z^5*d^2 +
  6327182622720000*z^4*d^3 +
  21354241351680000*z^4*d^2 +
  275094896640000000*z^4*d +
  4745386967040000*z^3*d^4 +
  35590402252800000*z^3*d^3 +
  57838787985715200*z^3*d^2 +
  3357533213491200000*z^3*d +
  5980323840000000000*z^3 +
  1581795655680000*z^2*d^5 +
  21354241351680000*z^2*d^4 +
  1890222554422118400*z^2*d^2 +
  16592788244643840000*z^2*d +
  49397474918400000000*z^2 +
  197724456960000*z*d^6 +
  5338560337920000*z*d^5 +
  17606656518673012416*z*d^2 +
  61893675474327552000*z*d +
  444880028160000*d^6 +
  38252131325082170736*d^2 +
  41498351136945638400*d

def compactCredit (d z : ℝ) : ℝ :=
  5484838825440000*d^5 +
  40205629019104800*d^4 +
  z * (155972272891084800*z^2*d^3 +
  60802935497011200*z*d^4 +
  254051727439411200*z*d^3 +
  598853443461120000000*z +
  871492035840000*d^5 +
  190859528289715200*d^4 +
  47293784227017600*d^3)

def compactMargin (d z : ℝ) : ℝ :=
  96705665492467200000 - 25771305532778711589*d^2 +
  (12905648479457884800 - 643847285768400*d^2 - 250245015840000*d^5)*d +
  (4930591424280576000000 - compactDebit d z)*z + compactCredit d z

set_option maxHeartbeats 1400000 in
theorem compact_debit_mono {d z a b : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (ha : d ≤ a) (hb : z ≤ b) : compactDebit d z ≤ compactDebit a b := by
  have ha' := hd.trans ha
  have hb' := hz.trans hb
  have h0 : 3163591311360000*z^5*d^2 ≤ 3163591311360000*b^5*a^2 := by
    gcongr
  have h1 : 6327182622720000*z^4*d^3 ≤ 6327182622720000*b^4*a^3 := by
    gcongr
  have h2 : 21354241351680000*z^4*d^2 ≤ 21354241351680000*b^4*a^2 := by
    gcongr
  have h3 : 275094896640000000*z^4*d ≤ 275094896640000000*b^4*a := by
    gcongr
  have h4 : 4745386967040000*z^3*d^4 ≤ 4745386967040000*b^3*a^4 := by
    gcongr
  have h5 : 35590402252800000*z^3*d^3 ≤ 35590402252800000*b^3*a^3 := by
    gcongr
  have h6 : 57838787985715200*z^3*d^2 ≤ 57838787985715200*b^3*a^2 := by
    gcongr
  have h7 : 3357533213491200000*z^3*d ≤ 3357533213491200000*b^3*a := by
    gcongr
  have h8 : 5980323840000000000*z^3 ≤ 5980323840000000000*b^3 := by
    gcongr
  have h9 : 1581795655680000*z^2*d^5 ≤ 1581795655680000*b^2*a^5 := by
    gcongr
  have h10 : 21354241351680000*z^2*d^4 ≤ 21354241351680000*b^2*a^4 := by
    gcongr
  have h11 : 1890222554422118400*z^2*d^2 ≤ 1890222554422118400*b^2*a^2 := by
    gcongr
  have h12 : 16592788244643840000*z^2*d ≤ 16592788244643840000*b^2*a := by
    gcongr
  have h13 : 49397474918400000000*z^2 ≤ 49397474918400000000*b^2 := by
    gcongr
  have h14 : 197724456960000*z*d^6 ≤ 197724456960000*b*a^6 := by
    gcongr
  have h15 : 5338560337920000*z*d^5 ≤ 5338560337920000*b*a^5 := by
    gcongr
  have h16 : 17606656518673012416*z*d^2 ≤ 17606656518673012416*b*a^2 := by
    gcongr
  have h17 : 61893675474327552000*z*d ≤ 61893675474327552000*b*a := by
    gcongr
  have h18 : 444880028160000*d^6 ≤ 444880028160000*a^6 := by
    gcongr
  have h19 : 38252131325082170736*d^2 ≤ 38252131325082170736*a^2 := by
    gcongr
  have h20 : 41498351136945638400*d ≤ 41498351136945638400*a := by
    gcongr
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20)

theorem compact_debit_le {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hu : d ≤ 9/2) (hc : z + d/2 ≤ 143/40) :
    compactDebit d z ≤ 4330000000000000000000 := by
  rcases le_total d 3 with h|h
  · exact (compact_debit_mono hd hz h (show z ≤ 18/5 by linarith)).trans
      (by norm_num [compactDebit])
  exact (compact_debit_mono hd hz hu (show z ≤ 21/10 by linarith)).trans
    (by norm_num [compactDebit])

theorem compact_margin_pos {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hu : d ≤ 9/2) (hc : z + d/2 ≤ 143/40) (hl : d ≤ 37/20+2*z) :
    0 < compactMargin d z := by
  have hn := mul_le_mul_of_nonneg_right (compact_debit_le hd hz hu hc) hz
  have ha : 0 ≤ (12905648479457884800 - 643847285768400*d^2 -
      250245015840000*d^5)*d := by
    apply mul_nonneg _ hd
    linarith [pow_le_pow_left₀ hd hu 2,pow_le_pow_left₀ hd hu 5]
  have hq : d^2 ≤ (37/20)^2 + 127/10*z := by
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ d+37/20 by linarith),
      mul_le_mul_of_nonneg_right hu hz]
  have hb : 0 ≤ compactCredit d z := by unfold compactCredit; positivity
  unfold compactMargin
  linarith only [ha,hq,hz,hn,hb]

set_option maxHeartbeats 3000000 in
theorem compact_margin_identity (d e : ℝ) :
    let T := 23/100*(47/10-e-d/2)
    let U := 23/100*(47/10-e/2)
    13107200000000000000 *
      (T*(60+6*(d*T)+(d*T)^2) * den (-(e*U)) -
       U*(60-6*(e*U)+(e*U)^2) * den (d*T)) =
    (d+e)*compactMargin d (143/40-e-d/2) := by
  dsimp only [den,compactMargin,compactCredit,compactDebit]
  ring

end SharpGap


