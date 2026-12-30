import RegCurvature
import ChordStationary

/-! Strictness of the middle defect comes from two applications of
Rolle's theorem. The convex combination used here is interior to
both outer prices even when curvature is unknown at the prices. -/
noncomputable section
open Real Set Profiles
namespace Selection

theorem reg_two_roots {f : ℝ → ℝ} {p q v w D : ℝ}
    (hf : StrictConvexOn ℝ (Icc (-p) q) f)
    (hv : v ∈ Ioo (-p) 0) (hw : w ∈ Ioo 0 q)
    (hf0 : f 0 = 1) (hv' : f v = D) (hw' : f w = D) :
    1 < D := by
  have hvw := hv.2.trans hw.1
  have ha := div_pos hw.1 (sub_pos.mpr hvw)
  have hb := div_pos (neg_pos.mpr hv.2) (sub_pos.mpr hvw)
  have he : w/(w-v)+(-v)/(w-v) = 1 := by
    rw [← add_div,← sub_eq_add_neg,div_self (sub_pos.mpr hvw).ne']
  have hs := hf.2 ⟨hv.1.le,hvw.le.trans hw.2.le⟩ ⟨hv.1.le.trans hvw.le,hw.2.le⟩
    hvw.ne ha hb he
  simp only [smul_eq_mul] at hs
  rw [show w/(w-v)*v + (-v)/(w-v)*w = 0 by ring,hf0,hv',hw',← add_mul,he,one_mul] at hs
  exact hs

theorem reg_weighted {a f : ℝ → ℝ} {x y p q S Λ β : ℝ}
    (hb : 0 < β) (hp : 0 < p) (hq : 0 < q) (hS : 0 < S)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (ha0 : a (-p) = 0) (ha1 : a 0 = x) (ha2 : a q = x+y)
    (ha : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (h0 : f 0 = 1) (hc : ContinuousOn f (Icc (-p) q))
    (hf : StrictConvexOn ℝ (Icc (-p) q) f) :
    let d := Λ*S-1
    1 < Λ*S ∧ d/chordR (β*p) ≤ f (-p)-Λ*S ∧
      (chordF β q + (y/x)^2/chordF β p)*d ≤
        exp ((1-β)*q) * (f q-Λ*S) + (y/x)^2*exp (-((1-β)*p)) * (f (-p)-Λ*S) := by
  intro d
  have h1 : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc le_rfl hq.le
  have h2 : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc (neg_nonpos.mpr hp.le) le_rfl
  have hl : β*(a 0-a (-p)) = Λ*(exp (-(β*(-p)))-exp (-(β*0))) := by
    simpa only [ha1,ha0,sub_zero,mul_neg,neg_neg,mul_zero,neg_zero,exp_zero] using hx'
  have hr : β*(a q-a 0) = Λ*(exp (-(β*0))-exp (-(β*q))) := by
    simpa [ha1,ha2] using hy'
  obtain ⟨v,hv,hv'⟩ := profile_equal_point (neg_neg_of_pos hp) hb hS
    (fun t ht => ha t (h1 ht)) hl
  obtain ⟨w,hw,hw'⟩ := profile_equal_point hq hb hS (fun t ht => ha t (h2 ht)) hr
  have hsum : 1+d = Λ*S := by unfold d; ring
  have hL := chordMean_zero (a := a) (Λ := Λ) hb hS (neg_nonpos.mpr hp.le)
    (hc.mono h1) (fun t ht => ha t (h1 ht)) hl
  have hR := chordMean_zero (a := a) (Λ := Λ) hb hS hq.le
    (hc.mono h2) (fun t ht => ha t (h2 ht)) hr
  have hB := weightedLeftDefect (d := d) hb hp h0 (hc.mono h1)
    (hf.convexOn.subset h1 (convex_Icc _ _)) (by simpa only [hsum] using hL)
  have hA := weightedRightDefect (d := d) hb hq h0 (hc.mono h2)
    (hf.convexOn.subset h2 (convex_Icc _ _)) (by simpa only [hsum] using hR)
  rw [hsum] at hA hB
  refine ⟨reg_two_roots hf hv hw h0 hv' hw',hB,?_⟩
  have hE : (y/x)^2/chordF β p*d = (y/x)^2*exp (-((1-β)*p))*(d/chordR (β*p)) := by
    simp only [chordF,exp_neg,div_eq_mul_inv,mul_inv]
    ring
  rw [add_mul,hE]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hB (by positivity))
  rw [chordF,mul_assoc,mul_comm (chordR _)]
  exact mul_le_mul_of_nonneg_left hA (exp_pos _).le

theorem reg_gaussian {n : ℕ} {u c : Fin n → ℝ} {x y p q β Λ : ℝ}
    (hu : Law u) (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hreg : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) β s) :
    let S := gaussianM u c x
    let U := gaussianM u c 0
    let V := gaussianM u c (x+y)
    let d := Λ*S-1
    1 < Λ*S ∧ d/chordR (β*p) ≤ S*exp (β*(-p))/U-Λ*S ∧
      (chordF β q + (y/x)^2/chordF β p)*d ≤
        exp ((1-β)*q) * (S*exp (β*q)/V-Λ*S) +
        (y/x)^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U-Λ*S) := by
  intro S U V d
  let a := backMap u c x
  let f := scoreCurve u c β x a
  have hS : 0 < S := gaussianM_pos hu c x
  have ha0 : a (-p) = 0 := backMap_at hu c x _ _ (by
    rw [logGap_zero _ (gaussianJ_pos hu c 0),hl,neg_add_cancel])
  have ha1 : a 0 = x := backMap_at hu c x _ _ (by rw [zero_add])
  have ha2 : a q = x+y := backMap_at hu c x _ _ (by linarith only [hr])
  have hf0 : f 0 = 1 := by
    change S*exp (β*0)/gaussianM u c (a 0) = 1
    rw [ha1,mul_zero,exp_zero,mul_one]
    exact div_self hS.ne'
  have hh (t) (ht : t ∈ Icc (-p) q) :=
    scoreCurve_back hu c β x a t (backMap_deriv hu c hx hy hl hr t ht)
  have h := reg_weighted hb hp hq hS hx' hy' ha0 ha1 ha2
    (fun t ht => (hh t ht).1) hf0 (fun t ht => (hh t ht).2.continuousAt.continuousWithinAt)
    (reg_convex hu hx hy hl hr hreg)
  have hfp : f (-p) = S*exp (β*(-p))/U := by
    change S*exp (β*(-p))/gaussianM u c (a (-p)) = S*exp (β*(-p))/gaussianM u c 0
    rw [ha0]
  have hfq : f q = S*exp (β*q)/V := by
    change S*exp (β*q)/gaussianM u c (a q) = S*exp (β*q)/gaussianM u c (x+y)
    rw [ha2]
  change 1 < Λ*S ∧ d/chordR (β*p) ≤ f (-p)-Λ*S ∧
      (chordF β q + (y/x)^2/chordF β p)*d ≤
        exp ((1-β)*q) * (f q-Λ*S) + (y/x)^2*exp (-((1-β)*p)) * (f (-p)-Λ*S) at h
  rw [hfp,hfq] at h
  exact h

end Selection
