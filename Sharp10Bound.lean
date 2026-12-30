import Sharp9Tangent

/-! Elementary product estimates for the variation of an expression
between two points at distance h. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def Sharp10Pair (h a b A L : ℝ) : Prop :=
  |a| ≤ A ∧ |b| ≤ A ∧ |a-b| ≤ L*h

variable {h a b c d A B L M : ℝ}

theorem sharp10_fixed (h : ℝ) (ha : |a| ≤ A) : Sharp10Pair h a a A 0 :=
  ⟨ha,ha,by simp⟩

theorem sharp10_plus (ha : Sharp10Pair h a b A L) (hb : Sharp10Pair h c d B M) :
    Sharp10Pair h (a+c) (b+d) (A+B) (L+M) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),
    (abs_add_le _ _).trans (add_le_add ha.2.1 hb.2.1),?_⟩
  rw [show a+c-(b+d) = (a-b)+(c-d) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha.2.2 hb.2.2)

theorem sharp10_times (ha : Sharp10Pair h a b A L) (hb : Sharp10Pair h c d B M) :
    Sharp10Pair h (a*c) (b*d) (A*B) (A*M+B*L) := by
  have hA := (abs_nonneg a).trans ha.1
  have hB := (abs_nonneg c).trans hb.1
  refine ⟨by rw [abs_mul]; exact mul_le_mul ha.1 hb.1 (abs_nonneg _) hA,
    by rw [abs_mul]; exact mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) hA,?_⟩
  rw [show a*c-b*d = a*(c-d)+d*(a-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc B]
  exact add_le_add (mul_le_mul ha.1 hb.2.2 (abs_nonneg _) hA)
    (mul_le_mul hb.2.1 ha.2.2 (abs_nonneg _) hB)

theorem sharp10_sq (ha : Sharp10Pair h a b A L) :
    Sharp10Pair h (a^2) (b^2) (A*A) (A*L+A*L) := by
  rw [sq,sq]
  exact sharp10_times ha ha

theorem sharp10_slope_bound {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    {r : ℝ} (hr : |x| ≤ r) (hu : ∀ z : ℝ, |z| ≤ r → |deriv f z| ≤ L) :
    |f x - f 0| ≤ L*|x| := by
  rcases lt_trichotomy 0 x with hp|rfl|hp
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hp hd.continuous.continuousOn
      (fun t _ => (hd t).hasDerivAt)
    have hm := hu t (by rw [abs_of_pos ht.1]; exact ht.2.le.trans ((le_abs_self x).trans hr))
    rw [he,abs_div,sub_zero] at hm
    exact (div_le_iff₀ (abs_pos.mpr hp.ne')).mp hm
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hp hd.continuous.continuousOn
    (fun t _ => (hd t).hasDerivAt)
  have hm := hu t (by rw [abs_of_neg ht.2]; linarith only [ht.1,neg_le_abs x,hr])
  rw [he,abs_div,zero_sub,abs_neg,abs_sub_comm (f 0)] at hm
  exact (div_le_iff₀ (abs_pos.mpr hp.ne)).mp hm

theorem sharp10_pair_bound {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    {r : ℝ} (hr : |x| ≤ r) (hL : 0 ≤ L) (hu : ∀ z : ℝ, |z| ≤ r → |deriv f z| ≤ L)
    (hb : |f 0|+L*r ≤ A) : Sharp10Pair |x| (f x) (f 0) A L := by
  have hs := sharp10_slope_bound hd hr hu
  have hi := mul_le_mul_of_nonneg_left hr hL
  have he := abs_add_le (f x-f 0) (f 0)
  rw [sub_add_cancel] at he
  exact ⟨by linarith only [he,hs,hb,hi],
    by linarith only [abs_nonneg (f x-f 0),hs,hb,hi],hs⟩

end Selection
