import Gap8Asym
import Gap8FiveMode

/-! A single asymmetric cubic test controls the whole range from five. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x z m : ℝ}

theorem gap8_asym_drift (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1 ≤ millsL (z-x))
    (hm : 5 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.7) (t : ℝ) :
    let a := millsL t-millsL z
    let d := m-millsL z
    (7-m*d+m*a)*a^2 ≤ a*gap8P d a*(millsL t-gaussianReverseSum p v (t-x)) := by
  let a := millsL t-millsL z
  let L := millsL z
  let H := gaussianReverseSum p v (t-x)
  let d := m-millsL z
  have hd0 := sub_nonneg.mpr hl
  have hP : 0 ≤ gap8P d a := (gap8_asym_pos hd0 hd a).1
  change (7-m*d+m*a)*a^2 ≤ a*gap8P d a*(millsL t-H)
  have haL : millsL t = a+L := by unfold a L;ring
  have hdL : L = m-d := by unfold d L;ring
  rcases le_total t z with ht|ht
  · have ha : a ≤ 0 := sub_nonpos.mpr (millsL_strict.monotone ht)
    have hsum : (1-a)*L ≤ H := by
      unfold L
      rw [← hz]
      unfold H gaussianReverseSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have htang := long_omega_tangent (z-x-v i) (t-x-v i)
      rw [(gaussianOmega_deriv _).deriv] at htang
      have hu := hle.trans (millsL_strict.monotone ((le_sub_self_iff _).mpr (hv i (mem_positiveSupport.mp hi))))
      have ht' : t-z ≤ a := by
        unfold a millsL
        linarith! only [gaussianOmega_strictAnti.antitone ht]
      have hm : (t-z)*millsL (z-x-v i) ≤ a := by
        apply (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)).trans
        rw [mul_one];exact ht'
      unfold millsL at hm
      linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (z-x-v i)).le]
    have hu : millsL t-H ≤ a*(m+1-d) := by
      rw [haL,hdL]
      rw [hdL] at hsum
      linarith only [hsum]
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hu (mul_nonpos_of_nonpos_of_nonneg ha hP))
    linear_combination mul_le_mul_of_nonneg_right (gap8_asym_left hd0 hd hm ha) (sq_nonneg a)
  have ha : 0 ≤ a := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hsum : (1+a)*H ≤ L := by
    unfold L
    rw [← hz]
    unfold H gaussianReverseSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have htang := long_omega_tangent (t-x-v i) (z-x-v i)
    rw [(gaussianOmega_deriv _).deriv] at htang
    have hu := hle.trans (millsL_strict.monotone (show z-x ≤ t-x-v i by
      linarith! only [ht,hv i (mem_positiveSupport.mp hi)]))
    have ht' : a ≤ t-z := by
      unfold a millsL
      linarith! only [gaussianOmega_strictAnti.antitone ht]
    have hm : a ≤ (t-z)*millsL (t-x-v i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht))
      rw [mul_one];exact ht'
    unfold millsL at hm
    linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (t-x-v i)).le]
  have hu : a*(m+1-d+a) ≤ (1+a)*(millsL t-H) := by
    rw [haL,hdL]
    rw [hdL] at hsum
    linarith only [hsum]
  apply le_of_mul_le_mul_right _ (show 0 < 1+a by positivity)
  linear_combination mul_le_mul_of_nonneg_right (gap8_asym_right hd0 hd hm ha) (sq_nonneg a) +
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha hP)

theorem gap8_asym_test (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1 ≤ millsL (z-x))
    (hm : 5 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.7) :
    let d := m-millsL z
    Gap8Bound p v x (fun t =>
      let a := millsL t-millsL z
      m*a^3+(4-m*d)*a^2-gap8B d-2*gap8C d*a) := by
  intro d
  let a := fun t => millsL t-millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (gap8B d+2*gap8C d*a t+3*(a t)^2)*millsV t)
    (hg.mul (((gap8_const (gap8B d)).add ((gap8_const (gap8C d)).mul hg)).add (hg.pow 2)))
    (((continuous_const.add (continuous_const.mul ha)).add
      (continuous_const.mul (ha.pow 2))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert h1.mul (((hasDerivAt_const t (gap8B d)).add (h1.const_mul (gap8C d))).add
      (h1.pow 2)) using 1
    push_cast
    ring
  intro t
  have hdr := gap8_asym_drift hv hz hle hm hl hd t
  have hpos := (gap8_asym_pos (sub_nonneg.mpr hl) hd (a t)).2
  dsimp only [a,d,gap8P] at hpos hdr ⊢
  linear_combination hdr + mul_le_mul_of_nonneg_left (millsV_lt_one t).le hpos

end Selection
