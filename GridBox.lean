import TiltStep

/-! A box of three omega enclosures certifies one lower step.
The derivative is controlled at both ends of its enclosing interval. -/
noncomputable section
open Real
namespace Selection

theorem grid_product_box {x l u : ℝ}
    (h : l ≤ gaussianOmega x ∧ gaussianOmega x ≤ u)
    (hl : 0 ≤ l) (hx : 0 ≤ x+l) :
    l*(x+l) ≤ millsL x * gaussianOmega x ∧
      millsL x * gaussianOmega x ≤ u*(x+u) := by
  unfold millsL
  rw [mul_comm (x + gaussianOmega x)]
  exact ⟨mul_le_mul h.1 (by linarith only [h.1]) hx (gaussianOmega_pos _).le,
    mul_le_mul h.2 (by linarith only [h.2]) (by linarith [h.1]) (hl.trans (h.1.trans h.2))⟩

theorem grid_cert {v b L vl V a A c C : ℝ}
    (hV : vl ≤ gaussianOmega v ∧ gaussianOmega v ≤ V)
    (hA : a ≤ gaussianOmega (v-b) ∧ gaussianOmega (v-b) ≤ A)
    (hC : c ≤ gaussianOmega (v+2*b) ∧ gaussianOmega (v+2*b) ≤ C)
    (hv : -2 ≤ v) (hv' : v ≤ 3) (hb : 0 ≤ b) (hb' : b ≤ 4) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hx : 0 ≤ v-b+a) (hc : 0 ≤ c) (hy : 0 ≤ v+2*b+c)
    (h1 : L*V ≤ 2*a + 2*c - 4*(2*A*(v-b+A) - 4*c*(v+2*b+c)))
    (h2 : L*V ≤ 2*a + 2*c + 4*(2*a*(v-b+a) - 4*C*(v+2*b+C))) :
    L ≤ tiltEnv v := by
  apply tiltEnv_step_four hv hv' hb hb'
  have hl := mul_le_mul_of_nonneg_left hV.2 hL
  obtain ⟨hax,hAx⟩ := grid_product_box hA ha hx
  obtain ⟨hcy,hCy⟩ := grid_product_box hC hc hy
  rw [(tiltNumerator_deriv v b).deriv]
  unfold tiltNumerator
  rcases le_total 0 (2*millsL (v-b)*gaussianOmega (v-b) -
      4*millsL (v+2*b)*gaussianOmega (v+2*b)) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hl,hA.1,hC.1,h1,hAx,hcy]
  rw [abs_of_nonpos h]
  linarith only [hl,hA.1,hC.1,h2,hax,hCy]

end Selection
