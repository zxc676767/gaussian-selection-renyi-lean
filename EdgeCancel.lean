import EdgeActual

/-! Cancellation between the two near-endpoint defects. A one-sided
trapezoidal error bound on the score suffices, without convexity of the
inverse profile or a sign condition on the upper defect. -/
noncomputable section
open Real
namespace Selection

theorem edge_cancel_pair {β p x S D : ℝ}
    (hb : 0 < β) (hx : 0 < x) (hS : 0 < S) (hp : 0 < p)
    (hD : D*(exp (β*p)-1) = β*x*S) :
    p*D ≤ x*S ∧ 2*p*D ≤ (1+exp (-(β*p)))*x*S := by
  have hz := mul_pos hb hp
  have he : 0 < exp (β*p)-1 := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have hd : 0 < D := pos_of_mul_pos_left
    (show 0 < D*(exp (β*p)-1) from hD.symm.trans_gt (mul_pos (mul_pos hb hx) hS)) he.le
  constructor
  · apply le_of_mul_le_mul_left _ hb
    linarith only [hD,mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) hd.le]
  have hsum : 2*(β*p) ≤ (1+exp (-(β*p)))*(exp (β*p)-1) := by
    have hid : exp (-(β*p))*exp (β*p) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    obtain ⟨h₁,h₂⟩ := profile_tiny_exp hz
    linarith only [hid,h₁,h₂]
  apply le_of_mul_le_mul_left _ he
  calc
    (exp (β*p)-1)*(2*p*D) = 2*p*(D*(exp (β*p)-1)) := by ring
    _ = 2*(β*p)*(x*S) := by rw [hD]; ring
    _ ≤ (1+exp (-(β*p)))*(exp (β*p)-1)*(x*S) :=
      mul_le_mul_of_nonneg_right hsum (mul_pos hx hS).le
    _ = _ := by ring

theorem edge_cancel_difference {β p x S U D B K : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1/4) (hx : 0 < x)
    (hU : 0 < U) (hu : U ≤ S) (hK : 0 ≤ K)
    (hp : 9/8*x ≤ p) (hU' : U*x ≤ p) (hp' : p ≤ U*x + x^2/2)
    (hS : S*x ≤ p + x^2/2) (htrap : x*(S+U)-2*p ≤ K*x^3/6)
    (hD : D*(exp (β*p)-1) = β*x*S) (hB : B = S*exp (β*(-p))/U-D) :
    D-1 ≤ 4/9*x ∧ D-1-B ≤ (4*K/27+1/8)*x^2 := by
  have hp0 := (mul_pos hU hx).trans_le hU'
  obtain ⟨hd₁,hd₂⟩ := edge_cancel_pair hb hx (hU.trans_le hu) hp0 hD
  constructor
  · apply le_of_mul_le_mul_left _ hp0
    linarith only [hd₁,hS,mul_le_mul_of_nonneg_right hp hx.le]
  have hs : (1-β*p)*U ≤ S*exp (-(β*p)) := by
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-(β*p))) hU.le,
      mul_le_mul_of_nonneg_right hu (exp_pos (-(β*p))).le]
  have hl : x*S*exp (-(β*p)) + (1-β*p)*(p-U*x) ≤ p*(S*exp (-(β*p))/U) := by
    rw [← mul_div_assoc,le_div_iff₀ hU]
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hU')]
  have he : p*(D-1-B) ≤ x*(S+U)-2*p + β*p*(p-U*x) := by
    rw [hB,mul_neg]
    linarith only [hl,hd₂]
  have ht : β*p*(p-U*x) ≤ p*x^2/8 := by
    linarith only [mul_le_mul_of_nonneg_left hp' (mul_pos hb hp0).le,
      mul_le_mul_of_nonneg_right hb' (mul_nonneg hp0.le (sq_nonneg x))]
  apply le_of_mul_le_mul_left _ hp0
  linarith only [he,ht,htrap,mul_le_mul_of_nonneg_right hp (mul_nonneg hK (sq_nonneg x))]

theorem edge_cancel_weight {β p x S D B K : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1/4) (hx : 0 < x) (hp : 0 < p)
    (hK : 0 ≤ K) (hpS : p ≤ S*x)
    (hd : D-1 ≤ 4/9*x) (hd' : D-1-B ≤ (4*K/27+1/8)*x^2) :
    D-1-exp (-((1-β)*p))*B ≤ (4*K/27+1/8+4*S/9)*x^2 := by
  let w := exp (-((1-β)*p))
  have hw : 0 < w := exp_pos _
  have hw' : w ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by linarith only [hb']) hp.le))
  have hw₁ : 1-w ≤ S*x := by
    unfold w
    linarith only [hpS,add_one_le_exp (-((1-β)*p)),mul_pos hb hp]
  have h₁ := (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hw')).trans
    (mul_le_mul_of_nonneg_right hw₁ (by positivity))
  have h₂ := (mul_le_mul_of_nonneg_left hd' hw.le).trans
    (mul_le_mul_of_nonneg_right hw' (by positivity))
  change D-1-w*B ≤ _
  linarith only [h₁,h₂]

theorem edge_cancel {β p q x y S U D A B m K : ℝ}
    (hb : 0.1 ≤ β) (hb' : β ≤ 1/4) (hx : 0 < x) (hy : 0 < y)
    (hU : 0 < U) (hu : U ≤ S) (hm : 1 ≤ m) (hd : m = 1 ∨ 1 ≤ D)
    (hK : 0 ≤ K) (hp : 9/8*x ≤ p) (hU' : U*x ≤ p) (hp' : p ≤ U*x + x^2/2)
    (hpS : p ≤ S*x) (hS : S*x ≤ p + x^2/2)
    (htrap : x*(S+U)-2*p ≤ K*x^3/6)
    (hD : D*(exp (β*p)-1) = β*x*S) (hB : B = S*exp (β*(-p))/U-D)
    (hmin : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*(D-1)/m) :
    exp ((1-β)*q)*A ≤ 4/9*(x+2*y)+(4*K/27+1/8+4*S/9)*y^2 := by
  have hb0 : 0 < β := by linarith only [hb]
  have hp0 := (mul_pos hU hx).trans_le hU'
  obtain ⟨h₁,h₂⟩ :=
    edge_cancel_difference hb0 hb' hx hU hu hK hp hU' hp' hS htrap hD hB
  have h₃ := edge_cancel_weight hb0 hb' hx hp0 hK hpS h₁ h₂
  have hdiv : (1+y/x)^2*(D-1)/m ≤ (1+y/x)^2*(D-1) := by
    rcases hd with e|e
    · rw [e,div_one]
    simpa only [div_one] using
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg (1+y/x)) (sub_nonneg.mpr e))
        zero_lt_one hm
  have ht : exp ((1-β)*q)*A ≤
      (1+2*(y/x))*(D-1) + (y/x)^2*(D-1-exp (-((1-β)*p))*B) := by
    linarith only [hmin.trans hdiv]
  refine ht.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (y/x)))).trans_eq ?_)
  field_simp
  ring

end Selection
