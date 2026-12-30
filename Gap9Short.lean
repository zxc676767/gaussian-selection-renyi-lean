import Gap9Asym
import Gap9Rise

/-! A localized cubic test below score five. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x z m : ℝ}

theorem gap9_asym_drift (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1.5 ≤ millsL (z-x))
    (hm : 4 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.7) (t : ℝ) :
    let a := millsL t-millsL z
    let d := m-millsL z
    (7-m*d+m*a)*a^2 ≤ a*gap9P d a*(millsL t-gaussianReverseSum p v (t-x)) := by
  let a := millsL t-millsL z
  let L := millsL z
  let H := gaussianReverseSum p v (t-x)
  let d := m-millsL z
  have hd0 := sub_nonneg.mpr hl
  have hP : 0 ≤ gap9P d a := (gap9_asym_pos hd0 hd a).1
  change (7-m*d+m*a)*a^2 ≤ a*gap9P d a*(millsL t-H)
  have haL : millsL t = a+L := by unfold a L;ring
  have hdL : L = m-d := by unfold d L;ring
  rcases le_total t z with ht|ht
  · have ha : a ≤ 0 := sub_nonpos.mpr (millsL_strict.monotone ht)
    have hsum : (1-1.5*a)*L ≤ H := by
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
      have hm : (t-z)*millsL (z-x-v i) ≤ 1.5*a := by
        apply (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)).trans
        linear_combination (3/2)*ht'
      unfold millsL at hm
      linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (z-x-v i)).le]
    have hu : millsL t-H ≤ a*(1+1.5*(m-d)) := by
      rw [haL,hdL]
      rw [hdL] at hsum
      linarith only [hsum]
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hu (mul_nonpos_of_nonpos_of_nonneg ha hP))
    linear_combination mul_le_mul_of_nonneg_right (gap9_asym_left hd0 hd hm ha) (sq_nonneg a)
  have ha : 0 ≤ a := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hsum : (1+1.5*a)*H ≤ L := by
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
    have hm : 1.5*a ≤ (t-z)*millsL (t-x-v i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht))
      linear_combination (3/2)*ht'
    unfold millsL at hm
    linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (t-x-v i)).le]
  have hu : a*(1+1.5*(m-d)+1.5*a) ≤ (1+1.5*a)*(millsL t-H) := by
    rw [haL,hdL]
    rw [hdL] at hsum
    linarith only [hsum]
  apply le_of_mul_le_mul_right _ (show 0 < 1+1.5*a by positivity)
  linear_combination mul_le_mul_of_nonneg_right (gap9_asym_right hd0 hd hm ha) (sq_nonneg a) +
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha hP)

theorem gap9_asym_test (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1.5 ≤ millsL (z-x))
    (hm : 4 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.7) :
    let d := m-millsL z
    Gap8Bound p v x (fun t =>
      let a := millsL t-millsL z
      m*a^3+(4-m*d)*a^2-gap9B d-2*gap9C d*a) := by
  intro d
  let a := fun t => millsL t-millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (gap9B d+2*gap9C d*a t+3*(a t)^2)*millsV t)
    (hg.mul (((gap8_const (gap9B d)).add ((gap8_const (gap9C d)).mul hg)).add (hg.pow 2)))
    (((continuous_const.add (continuous_const.mul ha)).add
      (continuous_const.mul (ha.pow 2))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert h1.mul (((hasDerivAt_const t (gap9B d)).add (h1.const_mul (gap9C d))).add
      (h1.pow 2)) using 1
    push_cast
    ring
  intro t
  have hdr := gap9_asym_drift hv hz hle hm hl hd t
  have hpos := (gap9_asym_pos (sub_nonneg.mpr hl) hd (a t)).2
  dsimp only [a,d,gap9P] at hpos hdr ⊢
  linear_combination hdr + mul_le_mul_of_nonneg_left (millsV_lt_one t).le hpos

def gap9Adjust (m d : ℝ) := m*d^2+8*d-2*gap9C d

theorem gap9_four_scalar {m l : ℝ} (hm : 4 ≤ m) (hl : l ≤ m) (t : ℝ) :
    let a := millsL t-l
    let d := m-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 7/4 +
      (gap9Adjust m d*millsL t+(-(gap9Adjust m d)*m-0.24)) ≤
      m*a^3+(4-m*d)*a^2-gap9B d-2*gap9C d*a := by
  dsimp only [gap9Adjust]
  have hm0 : 0 ≤ m := by linarith only [hm]
  linear_combination gap9_correction hm t + gap9_asym_cost (m-l) +
    2*mul_nonneg (mul_nonneg hm0 (sub_nonneg.mpr hl)) (sq_nonneg (millsL t-m))

variable {α h : ℝ}

theorem gap9_four (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 4 ≤ gaussianM p v x) (hy : 5/2 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/100 ≤ 2*(deriv (gaussianM p v) x)^2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m;linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap9_mode hp hv ht hx hm hy hz0 hz
  have hl := localCut_mode_bound hp v x z hz.symm.le
  have hs := gap9_asym_test hv hz (by linarith only [hle]) hm hl hd
  have hb := ((gap8_q_bound p v x).scale hm0).add hs
  let C := gap9Adjust m (m-millsL z)
  have he := (gap8_objective_value hp v x).add
    (((gap8_value_ell hp v x).scale C).add (gap8_value hp v x (-C*m-0.24)))
  have hval := fun hb => Gap8Bound.value hb hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [C,m,gap8Objective,gap8Third,millsQ]
    rw [gap8_sharp_algebra,add_assoc]
    exact add_le_add le_rfl (gap9_four_scalar hm hl t)))
  unfold m at h
  linarith only [h,sq_nonneg (deriv (gaussianM p v) x-1)]


theorem PriceSolution.gap9_compact (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let M := gaussianM p v
    let β := α-1
    M 0 < 4 ∧ ∃ t : ℝ, 0 < t ∧ t < 10 ∧ M t < 5 ∧
      (M t < 4 ∨ M t-t < 5/2) ∧
      1/10 ≤ β*(M t)^2 ∧ β*(M t)^2 < 1 ∧ deriv M t = β*(M t)^2 ∧
      log (1+β*t*M t)/β ≤ logGap (gaussianJ p v) t ∧
      2*(deriv M t)^2 ≤ M t * deriv (deriv M) t := by
  intro M β
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨t,ht,hu,hm,hL,hU,he,hlog,hbad,_⟩ := hs.gap8_five_compact ha h4
  have hor : M t < 4 ∨ M t-t < 5/2 := by
    by_contra! h
    have hd := gap9_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le h.1 h.2
    linarith only [hbad,hd]
  refine ⟨?_,t,ht,hu,hm,hor,hL,hU,he,hlog,hbad⟩
  by_contra! hh
  have hb := gap9_barrier hs.law (fun i hi => (hv i hi).1) hs.top hh ht.le hm.le
  exact hor.elim (not_lt_of_ge (hh.trans (gaussianM_increasing hs.law v ht).le))
    (not_lt_of_ge hb)

end Selection
