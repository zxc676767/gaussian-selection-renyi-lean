import Power10Rat

/-! Keep the Mills derivative term in the second rational test.
The resulting correction is large near the left endpoint, where a bare
bound by the comparison distribution loses too much. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def power10Extra (a t : ℝ) :=
  (0.85*power10X a t-0.45*(power10X a t)^2)*(1-millsV t)

theorem power10_extra_pg (a : ℝ) : Pg9 (power10Extra a) := by
  have hX := power10_xpg a
  exact (((Pg9.cn 0.85).mul hX).sub ((Pg9.cn 0.45).mul (hX.pow 2))).mul ((Pg9.cn 1).sub pg9_V)

theorem power10_weighted {x v P N D T f A : ℝ} (hd : 0 < D) (hv : v ≤ 1)
    (hp : A*D^2 ≤ N*D-P*T) (hh : f*D^2 ≤ P*(1+x)*D-(N*D-P*T)) :
    f+A*(1-v) ≤ P/D*(1+x)-(N*v*D-P*(T*v))/D^2 := by
  by_contra! h
  have h' := mul_lt_mul_of_pos_right h (pow_pos hd 2)
  have he : (P/D*(1+x)-(N*v*D-P*(T*v))/D^2)*D^2 =
      P*(1+x)*D-(N*D-P*T)*v := by
    field_simp
    ring
  rw [he] at h'
  linarith only [h',hh,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hv)]

set_option maxHeartbeats 1200000
theorem power10_extra_point {x v : ℝ} (hx : 0 ≤ x) (hv : v ≤ 1) :
    let P := x^2*(x+2.366)
    let N := 2*x*(x+2.366)+x^2
    let D := x^2+4.276*x+5.2
    let T := 2*x+4.276
    (x^2-0.91*x)+(0.85*x-0.45*x^2)*(1-v) ≤ P/D*(1+x)-(N*v*D-P*(T*v))/D^2 := by
  dsimp only
  apply power10_weighted (power10_den (by norm_num) _) hv
  · linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4,
      pow_nonneg hx 5,pow_nonneg hx 6]
  linarith only [sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4]

theorem Power10Law.tight_second {μ : Measure ℝ} {a : ℝ} {w : ℝ → ℝ}
    (h : Power10Law μ a w) (hs : Power10Slope a w) :
    (∫ t, (power10X a t)^2 ∂μ) + (∫ t, power10Extra a t ∂μ) ≤
      0.91*(∫ t, power10X a t ∂μ) := by
  let X := power10X a
  have hX : Pg9 X := power10_xpg a
  have hx (t : ℝ) : HasDerivAt X (millsV t) t := (millsL_deriv t).sub_const _
  have hx' (t : ℝ) (ht : a ≤ t) : 0 ≤ X t :=
    sub_nonneg.mpr (millsL_strict.monotone ht)
  have hd (x : ℝ) : HasDerivAt (fun y => y^2*(y+2.366)) (2*x*(x+2.366)+x^2) x := by
    simpa using ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).add_const 2.366)
  have hD := power10_den_deriv 4.276 5.2
  have hh (x : ℝ) : 0 < x^2+4.276*x+5.2 := power10_den (by norm_num) x
  have hG (t : ℝ) := ((hd (X t)).comp t (hx t)).div
    ((hD (X t)).comp t (hx t)) (hh (X t)).ne'
  have i2 := (hX.pow 2).sub ((Pg9.cn 0.91).mul hX)
  have ie := power10_extra_pg a
  have hi := h.test hs (i2.add ie) hG (by simp [X,power10X]) (by
    intro t ht
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hx' t ht])) (hh _).le)
    (fun t ht => power10_extra_point (hx' t ht) (millsV_lt_one t).le)
  rw [integral_add (h.finite i2) (h.finite ie),integral_sub (h.finite (hX.pow 2))
    ((h.finite hX).const_mul _),integral_mul_left] at hi
  linarith only [hi]

end Selection
