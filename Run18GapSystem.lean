import Run18Interpolation

/-! Two linearly independent gap vectors and the coefficients
of the interpolating combination at a third exponent. -/
noncomputable section
open Real Set
namespace Selection

variable {r s t a b c : ℝ}

theorem arc18_det (hc : 0 < c) (hb : c < b) (ha : b < a)
    (hr : 0 < r) (hs : r < s) :
    (a^r-b^r)*(b^s-c^s)-(a^s-b^s)*(b^r-c^r) ≠ 0 := by
  intro h
  have hg : a^r-b^r ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_rpow (hc.trans hb).le ha hr)).ne'
  let P := (a^s-b^s)/(a^r-b^r)
  have he : P*(a^r-b^r) = a^s-b^s := div_mul_cancel₀ _ hg
  have hf : P*(b^r-c^r) = b^s-c^s := by
    unfold P
    rw [div_mul_eq_mul_div,div_eq_iff hg]
    linarith only [h]
  have h1 : arc18Error r s s P 0 c = arc18Error r s s P 0 b := by
    unfold arc18Error
    linarith only [hf]
  have h2 : arc18Error r s s P 0 b = arc18Error r s s P 0 a := by
    unfold arc18Error
    linarith only [he]
  have hs' := hr.trans hs
  obtain ⟨u,hu,he1⟩ := arc18_between hr hs' hs' hc hb h1
  obtain ⟨v,hv,he2⟩ := arc18_between hr hs' hs' (hc.trans hb) ha h2
  have hx := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hc.trans hu.1).le
    (hu.2.trans hv.1) (sub_pos.mpr hs)) hs'
  unfold arc18Bend at he1 he2
  linarith only [hx,he1,he2]

theorem arc18_solve {A B C D : ℝ} (h : A*D-C*B ≠ 0) (U V : ℝ) :
    ∃ p q : ℝ, p*A+q*B = U ∧ p*C+q*D = V := by
  refine ⟨(D*U-B*V)/(A*D-C*B),(A*V-C*U)/(A*D-C*B),?_,?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff h]
    ring
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff h]
  ring

theorem arc18_gaps (hc : 0 < c) (hb : c < b) (ha : b < a) (ha' : a ≤ 1)
    (hr : 0 < r) (ht : r < t) (hs : t < s) :
    ∃ p q : ℝ, 1 < p+q ∧
      p*(a^r-b^r)+q*(a^s-b^s) = a^t-b^t ∧
      p*(b^r-c^r)+q*(b^s-c^s) = b^t-c^t := by
  have hn := arc18_det hc hb ha hr (ht.trans hs)
  rw [mul_comm (a^s-b^s)] at hn
  obtain ⟨p,q,hp,hq⟩ := arc18_solve hn (a^t-b^t) (b^t-c^t)
  refine ⟨p,q,arc18_total hc hb ha ha' hr ht hs ?_ ?_,hp,hq⟩
  · unfold arc18Error
    linarith only [hq]
  unfold arc18Error
  linarith only [hp]

end Selection

