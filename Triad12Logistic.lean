import Triad12Window

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {x y q : ℝ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

/-- A lower differential bound for the score controls its integral by an
elementary comparison flow. All derivatives are used on the actual price arc. -/
theorem triad12_tilt (hu : Law u) (hx : 0 < x)
    (hw : ∀ s ∈ Icc 0 (x+y), 0.27*gaussianM u c s-0.04*(gaussianM u c s)^2 ≤
      deriv (gaussianM u c) s) (s : ℝ) (hs : s ∈ Ioo x (x+y)) :
    gaussianM u c x * exp (0.27*(s-x)) ≤
      gaussianM u c s * exp (0.04*(logGap (gaussianJ u c) s-logGap (gaussianJ u c) x)) := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  let d := fun t => 0.04*(K t-K x)-0.27*(t-x)
  let F := fun t => M t * exp (d t)
  let D := fun t => (deriv M t+M t*(0.04*M t-0.27))*exp (d t)
  have hd (t) : HasDerivAt F (D t) t := by
    have h1 : HasDerivAt M (deriv M t) t := ((gaussianM_smooth hu c).1 t).hasDerivAt
    have h2 : HasDerivAt d (0.04*M t-0.27) t := by
      simpa only [mul_one] using (((gaussianLogGap_deriv hu c t).sub_const (K x)).const_mul 0.04).sub
        (((hasDerivAt_id' t).sub_const x).const_mul 0.27)
    convert h1.mul h2.exp using 1
    unfold D
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D hs.1
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hD : 0 ≤ D t := by
    apply mul_nonneg _ (exp_pos _).le
    unfold M
    linarith only [hw t ⟨(hx.trans ht.1).le,(ht.2.trans hs.2).le⟩]
  rw [he,le_div_iff₀ (sub_pos.mpr hs.1),zero_mul] at hD
  have h0 : F x = M x := by simp [F,d]
  rw [h0,sub_nonneg] at hD
  unfold F d at hD
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)] at hD
  exact hD

theorem triad12_logistic (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hw : ∀ s ∈ Icc 0 (x+y), 0.27*gaussianM u c s-0.04*(gaussianM u c s)^2 ≤
      deriv (gaussianM u c) s) :
    (exp (0.27*y)-1)*gaussianM u c x*0.04 ≤ 0.27*(exp (0.04*q)-1) := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  let F := fun t => 0.27*exp (0.04*(K t-K x))-0.04*M x*exp (0.27*(t-x))
  let D := fun t => 0.27*0.04*
      (M t*exp (0.04*(K t-K x))-M x*exp (0.27*(t-x)))
  have hd (t) : HasDerivAt F (D t) t := by
    have h1 := (((gaussianLogGap_deriv hu c t).sub_const (K x)).const_mul 0.04).exp
    have h2 := (((hasDerivAt_id' t).sub_const x).const_mul 0.27).exp
    convert (h1.const_mul 0.27).sub (h2.const_mul (0.04*M x)) using 1
    unfold D M K
    ring
  have hh : x < x+y := lt_add_of_pos_right x hy
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F D hh
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hD : 0 ≤ D s := mul_nonneg (by norm_num) (sub_nonneg.mpr (triad12_tilt hu hx hw s hs))
  rw [he,le_div_iff₀ (sub_pos.mpr hh),zero_mul] at hD
  unfold F K M at hD
  rw [hq,add_sub_cancel_left,sub_self,sub_self,mul_zero,mul_zero,exp_zero] at hD
  linarith only [hD]

end Selection
