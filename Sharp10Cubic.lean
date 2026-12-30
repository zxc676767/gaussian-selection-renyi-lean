import Sharp10Local

/-! Integrating the variation bound twice yields a cubic barrier and
triples the radius on which no numerical quadrature is needed. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


open SharpGap

theorem sharp10_barrier {a b e L : ℝ} {f d q : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, HasDerivAt d (q t) t)
    (hq : ∀ t, |t| ≤ 0.01 → |q t-q 0| ≤ L*|t|)
    (h0 : (0:ℝ) ∈ Icc a b) (hx : x ∈ Icc a b)
    (hs : ∀ t ∈ Icc a b, |t| ≤ 0.01 ∧ e*t = |t|) :
    (q 0/2-L/6*|x|)*x^2 ≤ f x-f 0-d 0*x := by
  let G := fun t => f t - f 0 - d 0*t - (q 0/2)*t^2 + (L/6*e)*t^3
  let D := fun t => d t - d 0 - q 0*t + (L/2*e)*t^2
  have h1 (t : ℝ) : HasDerivAt G (D t) t := by
    convert ((((hf t).sub_const (f 0)).sub ((hasDerivAt_id' t).const_mul (d 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (q 0/2))).add
        (((hasDerivAt_id' t).pow 3).const_mul (L/6*e)) using 1
    unfold D
    norm_num
    ring
  have h2 (t : ℝ) : HasDerivAt D (q t - q 0 + L*(e*t)) t := by
    convert (((hd t).sub_const (d 0)).sub ((hasDerivAt_id' t).const_mul (q 0))).add
      (((hasDerivAt_id' t).pow 2).const_mul (L/2*e)) using 1
    norm_num
    ring
  have hm : MonotoneOn D (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (h2 t).continuousAt.continuousWithinAt)
      (fun t _ => (h2 t).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨ha,he⟩ := hs t (interior_subset ht)
    rw [(h2 t).deriv,he]
    linarith only [hq t ha,neg_le_abs (q t-q 0)]
  have hG0 : G 0 = 0 := by simp [G]
  have hD0 : D 0 = 0 := by simp [D]
  have hG : 0 ≤ G x := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope G D h
        (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
      have hi := hm (show t ∈ Icc a b from ⟨hx.1.trans ht.1.le,ht.2.le.trans h0.2⟩) h0 ht.2.le
      rw [he,hD0,div_le_iff₀ (sub_pos.mpr h),zero_mul,hG0] at hi
      linarith only [hi]
    · exact hG0.ge
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope G D h
      (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
    have hi := hm h0 (show t ∈ Icc a b from ⟨h0.1.trans ht.1.le,ht.2.le.trans hx.2⟩) ht.1.le
    rw [he,hD0,le_div_iff₀ (sub_pos.mpr h),zero_mul,hG0] at hi
    linarith only [hi]
  rw [← (hs x hx).2]
  unfold G at hG
  linarith only [hG]

theorem sharp10_remainder {L : ℝ} {f d q : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, HasDerivAt d (q t) t)
    (hq : ∀ t, |t| ≤ 0.01 → |q t-q 0| ≤ L*|t|) (hx : |x| ≤ 0.01) :
    (q 0/2-L/6*|x|)*x^2 ≤ f x-f 0-d 0*x := by
  rcases le_total x 0 with h|h
  · refine sharp10_barrier (e := -1) hf hd hq (right_mem_Icc.mpr h) (left_mem_Icc.mpr h) ?_
    intro t ht
    rw [abs_of_nonpos ht.2]
    exact ⟨by linarith only [hx,ht.1,neg_le_abs x],by ring⟩
  refine sharp10_barrier (e := 1) hf hd hq (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) ?_
  intro t ht
  rw [abs_of_nonneg ht.1]
  exact ⟨ht.2.trans ((le_abs_self _).trans hx),one_mul _⟩

theorem sharp10_taylor (hx : |x| ≤ 0.01) (hne : x ≠ 0) :
    (0.00135-1.5*|x|)*x^2 < sharp10F x := by
  have h := sharp10_remainder sharp10F_deriv sharp10U_deriv (fun _ => sharp10V_move) hx
  rw [sharp10F_zero,sharp10U_zero,zero_mul,sub_zero,sub_zero] at h
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith only [sharp10V_lower])
    (sq_pos_of_ne_zero hne)) h

theorem sharp10F_cubic_strict (hx : |x| ≤ 0.0009) (hne : x ≠ 0) : 0 < sharp10F x :=
  lt_of_le_of_lt (mul_nonneg (by linarith only [hx] : 0 ≤ 0.00135-1.5*|x|) (sq_nonneg x))
    (sharp10_taylor (by linarith only [hx]) hne)

theorem sharp10F_cubic (hx : |x| ≤ 0.0009) : 0 ≤ sharp10F x := by
  rcases eq_or_ne x 0 with rfl|hne
  · exact sharp10F_zero.ge
  exact (sharp10F_cubic_strict hx hne).le

theorem sharp10_cubic_test : Sharp9Test sharp9Kappa (triadOrder-1) 0.0009 := by
  refine ⟨by linarith only [sharp10_k.1],by linarith only [sharp10_k.2],?_⟩
  intro t ht
  exact sharp10F_cubic (abs_le.mpr ⟨ht.1.le,by linarith only [ht.2]⟩)

theorem sharp10_cubic_secant {i j l : Fin n} (hα : triadOrder ≤ α) (hp : Law p)
    (hn : (positiveSupport p).card = 3) (hi : 0 < p i) (hj : 0 < p j) (hl : 0 < p l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h2 : v l ≤ v j) (h1 : v j ≤ v i) (h3 : v l < v i) (hs : v i-v l ≤ 0.0009) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v l) :=
  sharp9_small (sharp9_monotone sharp10_cubic_test (by norm_num)
    (sub_le_sub_right hα 1)) (by norm_num)
    (by linarith only [triad_interval.1,hα]) hp hn hi hj hl hij hil hjl h1 h2 h3 hs

end Selection
