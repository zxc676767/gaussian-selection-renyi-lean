import Full10Chord

/-! Directional estimates for the two increments in the Stein calculation.
The expanding side can use a tangent in place of the finite chord. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem full10_mono : StrictMono millsV := strictMono_of_deriv_pos fun t => by
  rw [(millsV_deriv t).deriv]
  exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)

theorem full10_mills_tangent {z r : ℝ} (hr : 0 ≤ r) :
    millsV z*r ≤ millsL (z+r)-millsL z ∧
    (1-millsV z)*r ≤ gaussianOmega (z-r)-gaussianOmega z := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp
  have hl : z < z+r := by linarith only [h]
  have hu : z-r < z := by linarith only [h]
  constructor
  · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope millsL millsV hl
      (fun s _ => (millsL_deriv s).continuousAt.continuousWithinAt) (fun s _ => millsL_deriv s)
    have hi := full10_mono hw.1
    rw [he,lt_div_iff₀ (sub_pos.mpr hl)] at hi
    linarith only [hi]
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope millsL millsV hu
    (fun s _ => (millsL_deriv s).continuousAt.continuousWithinAt) (fun s _ => millsL_deriv s)
  have hi := full10_mono hw.2
  rw [he,div_lt_iff₀ (sub_pos.mpr hu)] at hi
  unfold millsL at hi
  linarith only [hi]

theorem full10_increment {a b c d C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (k1 : a+d+1/3 ≤ C*a*d) (k2 : b+c+1/3 ≤ C*b*c)
    {s z : ℝ} (h1 : a ≤ millsV z) (h2 : b ≤ 1-millsV (z-s))
    (h3 : 1.5*c ≤ millsL z-millsL (z-1.5))
    (h4 : 1.5*d ≤ gaussianOmega (z-s)-gaussianOmega (z-s+1.5)) (r : ℝ) :
    let u := millsL (z+r) - millsL z
    let w := gaussianOmega (z-s) - gaussianOmega (z+r-s)
    r^2/3+r*(u+w) ≤ C*u*w*nearH r := by
  dsimp only
  rw [show z+r-s = z-s+r by ring]
  rcases le_total 0 r with hr|hr
  · have hl := (mul_le_mul_of_nonneg_right h1 hr).trans (full10_mills_tangent hr).1
    have hR := (gap9_right_growth hd.le (z-s) h4 r hr).1
    exact gap9_chord_combine ha hd k1 hr hl hR
  have hr' := neg_nonneg.mpr hr
  have hl := (gap9_left_growth hc.le z h3 (-r) hr').1
  rw [sub_neg_eq_add] at hl
  have hR := (mul_le_mul_of_nonneg_right h2 hr').trans (full10_mills_tangent hr').2
  rw [sub_neg_eq_add] at hR
  have hu := gap9_chord_combine (a := -(gaussianOmega (z-s)-gaussianOmega (z-s+r))) hb hc
    k2 hr' (by linarith only [hR]) hl
  rw [show nearH (-r) = nearH r from by simp [nearH]] at hu
  linear_combination hu

theorem full10_split {a b c d C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (k1 : a+d+1/3 ≤ C*a*d) (k2 : b+c+1/3 ≤ C*b*c)
    {s z : ℝ} (h1 : a ≤ millsV z) (h2 : b ≤ 1-millsV (z-s))
    (h3 : 1.5*c ≤ millsL z-millsL (z-1.5))
    (h4 : 1.5*d ≤ gaussianOmega (z-s)-gaussianOmega (z-s+1.5))
    (he : millsL z = gaussianOmega (z-s)) (t : ℝ) :
    1 ≤ C*nearProduct s (millsL z) t + nearSteinD (t-z) +
      (gaussianOmega (t-s) - millsL t)*nearStein (t-z) := by
  have h := full10_increment ha hb hc hd k1 k2 h1 h2 h3 h4 (t-z)
  dsimp only at h
  rw [show z+(t-z) = t by ring] at h
  have hu := gap9_stein_algebra h
  rw [← he] at hu
  unfold nearProduct
  linarith only [hu]

end Selection
