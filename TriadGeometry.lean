import FisherHull

/-! The score bound on the three-label offset hull controls both
the total displacement and the last displacement. -/
noncomputable section
open Real Set
namespace Selection

theorem triad_geometry {n : ℕ} {p v : Fin n → ℝ} {i : Fin n} (hp : Law p)
    (hn : (positiveSupport p).card = 3) (hi : 0 < p i) {x y q : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hv : v i = -(x+y))
    (h0 : gaussianM p v 0 < 3/2) (ha : 5 ≤ gaussianM p v (x+y))
    (he : logGap (gaussianJ p v) (x+y) - logGap (gaussianJ p v) x = q)
    (hq : q ≤ 16) :
    21/4 < x+y ∧ y ≤ 4.63 ∧ 5*y-y^2/3 ≤ q := by
  let M := gaussianM p v
  let K := logGap (gaussianJ p v)
  have hd (u : ℝ) : HasDerivAt (fun t => M t - 2*t/3) (deriv M u - 2/3) u := by
    simpa only [mul_one] using
      (((gaussianM_smooth hp v).1 u).hasDerivAt.sub
        (((hasDerivAt_id' u).const_mul 2).div_const 3))
  have hM : AntitoneOn (fun t => M t - 2*t/3) (Iic (x+y)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    have ht' : t ≤ x+y := mem_Iic.mp (interior_subset ht)
    have h := (gaussianM_fisher hp (by omega) hi (show v i ≤ -t by linarith)).2
    rw [neg_neg,hn] at h
    norm_num at h
    unfold M
    linarith
  change M 0 < _ at h0
  change 5 ≤ M (x+y) at ha
  change K (x+y) - K x = q at he
  have hback (u : ℝ) (hu : 0 ≤ u) : 5*u-u^2/3 ≤ K (x+y)-K (x+y-u) := by
    have hD (t : ℝ) :
        HasDerivAt (fun z => K (x+y) - K (x+y-z) - (5*z-z^2/3))
          (M (x+y-t) - 5 + 2*t/3) t := by
      have h := hasDerivAt_id' t
      convert (((gaussianLogGap_deriv hp v _).comp t (h.const_sub (x+y))).const_sub
        (K (x+y))).sub ((h.const_mul 5).sub ((h.pow 2).div_const 3)) using 1
      norm_num [Function.comp_def, M]
      ring
    have hm : MonotoneOn (fun z => K (x+y) - K (x+y-z) - (5*z-z^2/3)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t _ => (hD t).continuousAt.continuousWithinAt)
        (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(hD t).deriv]
      have ht' : 0 ≤ t := interior_subset ht
      have hl : x+y-t ≤ x+y := by linarith
      linarith [hM (mem_Iic.mpr hl) right_mem_Iic hl]
    have hf := hm left_mem_Ici (mem_Ici.mpr hu) hu
    norm_num at hf
    linarith
  refine ⟨?_,?_,?_⟩
  · have hl : 0 ≤ x+y := by linarith
    linarith [hM (mem_Iic.mpr hl) right_mem_Iic hl]
  · by_contra! h
    have hK : StrictMono K := strictMono_of_deriv_pos (fun t => by
      unfold K
      rw [(gaussianLogGap_deriv hp v t).deriv]
      exact gaussianM_pos hp v t)
    linarith [hback 4.63 (by norm_num), hK (show x < x+y-4.63 by linarith)]
  have h := hback y hy.le
  rw [add_sub_cancel_right, he] at h
  exact h

end Selection

