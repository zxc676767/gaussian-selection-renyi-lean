import RegScalar
import RegMean
import RegTail

/-! Necessary alternatives for the second-variation test on a three-level
face. Neither the endpoint signs nor an inverse-map hypothesis is an
input. The curvature failure is at a strictly positive displacement. -/
noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {x y p q m β Λ : ℝ}

def regFailure (u c : Fin n → ℝ) (β a : ℝ) : Prop :=
  let M := gaussianM u c
  let J := gaussianJ u c
  ∃ s ∈ Ioo 0 a, regMargin M β s ≤ 0 ∧
    J (-s)*(((M s)^2-deriv M s)*((M s)^2-2*deriv M s) +
      (β*(M s)^2-deriv M s)^2) < M s*shortThirdCap u c (-s)

theorem reg_alternatives (hu : Law u)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hΛ : 0 < Λ)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hp0 : 9/8*x ≤ p) (hsq : y^2 ≤ 4*q) (hm : 1 ≤ m)
    (ht : let S := gaussianM u c x
          let V := gaussianM u c (x+y)
          let U := gaussianM u c 0
          exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) +
            (y/x)^2*exp (-((1-β)*p))*(S*exp (β*(-p))/U-Λ*S) ≤
              (1+y/x)^2*(Λ*S-1)/m) :
    regFailure u c β (x+y) ∨
      (m < 2 ∧ p < 2 ∧ x < 16/9 ∧ exp (3*q/4) ≤ 1+y/x*(2+q) ∧ (q < 9 ∨ x < 0.1)) := by
  by_cases hh : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) β s
  case neg =>
    push_neg at hh
    obtain ⟨s,hsi,hh⟩ := hh
    exact Or.inl ⟨s,hsi,hh,reg_cut_failure hu c hh⟩
  obtain ⟨hd,_,hbound⟩ := reg_gaussian hu hx hy hβ hp hq hl hr hx' hy' hh
  have hs : 1-exp (-(β*q)) = y/x*(exp (β*p)-1) := by
    apply mul_left_cancel₀ hΛ.ne'
    rw [← hy',mul_left_comm,← hx']
    field_simp
    ring
  have hout : ¬(2 ≤ m ∨ 2 ≤ p ∨ 1+y/x*(2+q) < exp (3*q/4)) := by
    intro h
    have hlt := mul_lt_mul_of_pos_right (reg_scalar hβ hβ' hp hq (div_pos hy hx) hm hs h)
      (sub_pos.mpr hd)
    rw [div_mul_eq_mul_div] at hlt
    exact (not_le_of_gt hlt) (hbound.trans ht)
  push_neg at hout
  obtain ⟨hm',hp',he⟩ := hout
  refine Or.inr ⟨hm',hp',by linarith only [hp0,hp'],he,?_⟩
  exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' =>
    (not_lt_of_ge he) (reg_last_exp (le_of_not_gt h) h' hy hsq)

theorem reg_contact (hu : Law u)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hβ : 0 < β)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    let M := gaussianM u c
    ∃ s ∈ Ioo 0 (x+y), deriv M s = β*(M s)^2 := by
  intro M
  let a := backMap u c x
  let f := scoreCurve u c β x a
  have hS : 0 < M x := gaussianM_pos hu c x
  have ha0 : a (-p) = 0 := backMap_at hu c x _ _ (by
    rw [logGap_zero _ (gaussianJ_pos hu c 0),hl,neg_add_cancel])
  have ha1 : a 0 = x := backMap_at hu c x _ _ (by rw [zero_add])
  have ha2 : a q = x+y := backMap_at hu c x _ _ (by linarith only [hr])
  have ha (t) (ht : t ∈ Icc (-p) q) : HasDerivAt a (1 / M (a t)) t :=
    backMap_deriv hu c hx hy hl hr t ht
  have hf (t) (ht : t ∈ Icc (-p) q) :=
    scoreCurve_back hu c β x a t (ha t ht)
  have h1 : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc le_rfl hq.le
  have h2 : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc (neg_nonpos.mpr hp.le) le_rfl
  obtain ⟨v,hv,hv'⟩ := profile_equal_point (a := a) (f := f) (Λ := Λ) (neg_neg_of_pos hp) hβ hS
    (fun t ht => (hf t (h1 ht)).1) (by simpa [ha0,ha1] using hx')
  obtain ⟨w,hw,hw'⟩ := profile_equal_point (a := a) (f := f) (Λ := Λ) hq hβ hS
    (fun t ht => (hf t (h2 ht)).1) (by simpa [ha1,ha2] using hy')
  have hsub : Icc v w ⊆ Icc (-p) q := Icc_subset_Icc hv.1.le hw.2.le
  have hc : ContinuousOn f (Icc v w) := fun t ht =>
    (hf t (hsub ht)).2.continuousAt.continuousWithinAt
  obtain ⟨t,ht,hz⟩ := exists_deriv_eq_zero (hv.2.trans hw.1) hc (hv'.trans hw'.symm)
  have hti := hsub (Ioo_subset_Icc_self ht)
  have hma : StrictMonoOn a (Icc (-p) q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (ha s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(ha s (interior_subset hs)).deriv]
    exact one_div_pos.mpr (gaussianM_pos hu c _)
  have huq := (neg_nonpos.mpr hp.le).trans hq.le
  have hin : a t ∈ Ioo 0 (x+y) := by
    rw [← ha0,← ha2]
    exact ⟨hma (left_mem_Icc.mpr huq) hti (hv.1.trans ht.1),
      hma hti (right_mem_Icc.mpr huq) (ht.2.trans hw.2)⟩
  have hm : 0 < M (a t) := gaussianM_pos hu c _
  have hf' : 0 < f t := div_pos (mul_pos hS (exp_pos _)) hm
  change deriv (scoreCurve u c β x a) t = 0 at hz
  rw [(hf t hti).2.deriv] at hz
  have hg := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hf'.ne')
  exact ⟨a t,hin,(div_eq_iff (sq_pos_of_pos hm).ne').mp hg.symm⟩

end Selection
