import Orbit11Convex

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {α a b c A B C k l m j r s : ℝ}

theorem orbit11_tangent_right (ha : 1 < α) (hc : 0 ≤ c) (hA : c ≤ A) (ha' : A ≤ a) :
    α * c^(α-1) * (a-A) ≤ a^α - A^α := by
  rcases ha'.eq_or_lt with rfl|h
  · simp
  exact (orbit11_above ha hc hA h).le

/-- On the upper path a larger first block gives a smaller leading
probability, even when the two rows are far apart. -/
theorem orbit11_upper_join (ha : 1 < α) (hj : 0 ≤ j) (hm : 0 ≤ m)
    (hk : j+1 ≤ k) (hs : s = k-j+m)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c) (hCB : C ≤ B) (hBA : B < A)
    (hp : k*a+b+m*c = 1) (hq : j*A+B+s*C = 1)
    (he : k*a^α+b^α+m*c^α = j*A^α+B^α+s*C^α) : a < A := by
  by_contra! h
  subst s
  have ht := congrArg (fun t => α * C ^ (α-1)*t) (hp.trans hq.symm)
  dsimp only at ht
  have hv := mul_le_mul_of_nonneg_left
    (orbit11_tangent_right ha hC (hCB.trans hBA.le) h) hj
  have hw := orbit11_above ha hC hCB (hBA.trans_le h)
  have ha' := ((hC.trans hCB).trans hBA.le).trans h
  have hx := mul_le_mul_of_nonneg_left (orbit11_tangent ha hC ha')
    (sub_nonneg.mpr hk)
  have hy := orbit11_tangent ha hC hb
  have hz := mul_le_mul_of_nonneg_left (orbit11_tangent ha hC hc) hm
  linarith only [ht,hv,hw,hx,hy,hz,he]

theorem orbit11_lower_join (ha : 1 < α) (hl : 0 ≤ l) (hr : l+1 ≤ r)
    (hC : 0 < C) (hb : 0 ≤ b) (hc : 0 ≤ c) (hCB : C ≤ B) (hBA : B ≤ A)
    (hp : a+l*b+c = 1) (hq : A+r*B+C = 1)
    (he : a^α+l*b^α+c^α = A^α+r*B^α+C^α) : a < A := by
  by_contra! h
  have hB := hC.le.trans hCB
  have ht := congrArg (fun t => α * B ^ (α-1)*t) (hp.trans hq.symm)
  dsimp only at ht
  have hv := orbit11_tangent_right ha hB hBA h
  have hw := mul_le_mul_of_nonneg_left (orbit11_tangent ha hB hb) hl
  have hx := orbit11_tangent ha hB hc
  have hy := mul_le_mul_of_nonneg_left (orbit11_tangent ha hB (le_refl 0)) (sub_nonneg.mpr hr)
  have hz := orbit11_below ha (le_refl 0) hCB hC
  rw [zero_rpow (zero_lt_one.trans ha).ne'] at hy hz
  linarith only [ht,hv,hw,hx,hy,hz,he]

end Selection
