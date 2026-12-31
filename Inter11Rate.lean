import Inter11Third
import ProfileTiny
import ProfileExclusion

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ}
  {p q x y Λ t r β : ℝ}

theorem inter11_near_growth (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hq : q ≤ 1) (hM : 5 ≤ gaussianM u c (x+y))
    (hxr : x ≤ r) (hrt : r ≤ t) (hty : t ≤ x+y) :
    deriv (gaussianM u c) t - deriv (gaussianM u c) r ≤ 0.4*q := by
  have hstep := (profile_tiny_geometry hu hx hy hq hM hr).1
  have hdiff := (gaussianM_smooth hu c).2
  rcases hrt.eq_or_lt with e|h
  · rw [e]
    linarith only [hstep,hy]
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope (deriv (gaussianM u c)) h
    (fun z _ => (hdiff z).continuousAt.continuousWithinAt)
    (fun z _ => (hdiff z).differentiableWithinAt)
  have hst := (gaussianM_difference hu c) (hs.2.trans_le hty)
  dsimp only at hst
  have hbound := gaussianM_second_inter11 hu c s
    (by linarith only [hst,hM,hstep,hq,hs.1,hxr])
  rw [he, div_le_iff₀ (sub_pos.mpr h)] at hbound
  linarith only [hbound,hxr,hty,hstep,hy]

theorem inter11_near_ratio (hu : Law u) (hx : 0 < x) (hy : 0 < y)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hq : q ≤ 1) (hM : 5 ≤ gaussianM u c (x+y))
    (hxr : x ≤ r) (hrt : r ≤ t) (hty : t ≤ x+y)
    (hhigh : 1 ≤ β*(gaussianM u c t)^2) (hcap : deriv (gaussianM u c) t < 2/3) :
    β - deriv (gaussianM u c) r / (gaussianM u c r)^2 ≤
      (1+1.2*q)*(β - deriv (gaussianM u c) t / (gaussianM u c t)^2) := by
  have hm := gaussianM_pos hu c r
  have hq0 : 0 ≤ q := by
    rw [←hr]
    exact (sub_pos.mpr (backMap_strict hu c (lt_add_of_pos_right x hy))).le
  have hh := inter11_near_growth hu hx hy hr hq hM hxr hrt hty
  have h1 := div_le_div_of_nonneg_left (gaussianM_deriv_pos hu c r).le
    (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le ((gaussianM_increasing hu c).monotone hrt) 2)
  refine (sub_le_sub_left h1 β).trans ?_
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (gaussianM_pos hu c t))
  rw [mul_assoc, sub_mul,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos (gaussianM_pos hu c t)).ne',
    div_mul_cancel₀ _ (sq_pos_of_pos (gaussianM_pos hu c t)).ne']
  linarith only [hh,mul_le_mul_of_nonneg_right hhigh hq0,mul_le_mul_of_nonneg_right hcap.le hq0]

def Inter11Factor (N q W : ℝ) : Prop := W = N ∨ (N = 3 ∧ q ≤ 1 ∧ W = 1+1.2*q)

set_option maxHeartbeats 1000000 in
theorem PriceSolution.inter11_deficit (hs : PriceSolution α h u c) (ha : 1 < α)
    {N W : ℝ} (hN : 1 ≤ N) (hW : Inter11Factor N q W)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (hM : 5 ≤ gaussianM u c (x+y))
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hx' : (α-1)*x = Λ*(exp ((α-1)*p)-1))
    (hy' : (α-1)*y = Λ*(1-exp (-((α-1)*q))))
    (hD : 1 < Λ*gaussianM u c x)
    (hc : ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s < 1-1/N)
    (heq : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y)) :
    Λ*gaussianM u c x-1 ≤ √W *
      (gaussianM u c x*exp ((α-1)*q)/gaussianM u c (x+y)-Λ*gaussianM u c x) := by
  let M := gaussianM u c
  let S := M x
  let a := backMap u c x
  let f := scoreCurve u c (α-1) x a
  let g := fun t => α-1-deriv M (a t)/(M (a t))^2
  let d := fun t => f t * g t
  have hS : 0 < S := gaussianM_pos hs.law c x
  have hb := sub_pos.mpr ha
  have hW1 : 1 ≤ W := by
    rcases hW with e|⟨_,_,e⟩ <;> linarith only [hN,e,hq]
  have ha1 : a 0 = x := backMap_at hs.law c x _ _ (by rw [zero_add])
  have ha2 : a q = x+y := backMap_at hs.law c x _ _ (by linarith only [hr])
  have h0 : f 0 = 1 := by
    change S * exp ((α-1)*0)/M (a 0) = 1
    rw [ha1,mul_zero,exp_zero,mul_one]
    exact div_self hS.ne'
  have hq' : S*exp ((α-1)*q)/M (x+y) = f q := by
    change _ = S*exp ((α-1)*q)/M (a q)
    rw [ha2]
  have hsub : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc_left (neg_nonpos.mpr hp.le)
  have hadd (t : ℝ) (ht : t ∈ Icc 0 q) := backMap_deriv hs.law c hx hy hl hr t (hsub ht)
  have hf (t : ℝ) (ht : t ∈ Icc 0 q) : HasDerivAt f (d t) t :=
    (scoreCurve_back hs.law c (α-1) x a t (hadd t ht)).2
  have hpos (t : ℝ) (_ht : t ∈ Icc 0 q) : 0 < f t :=
    div_pos (mul_pos hS (exp_pos _)) (gaussianM_pos hs.law c _)
  have hupper (t : ℝ) (_ht : t ∈ Icc 0 q) : g t ≤ α-1 :=
    sub_le_self _ (div_nonneg (gaussianM_deriv_pos hs.law c _).le (sq_nonneg _))
  have hcont : ContinuousOn d (Icc 0 q) := fun t ht =>
    ((hf t ht).continuousAt.mul
      (profile_rate_deriv hs.law c (α-1) a t (hadd t ht)).continuousAt).continuousWithinAt
  change Λ*S-1 ≤ √W * (S*exp ((α-1)*q)/M (x+y)-Λ*S)
  rw [hq']
  apply inter11_area (a := a) hq hb hS (zero_lt_one.trans_le hW1)
    (fun t ht => (scoreCurve_back hs.law c (α-1) x a t (hadd t ht)).1)
    (by rw [ha2,ha1,add_sub_cancel_left]; exact hy') hf hcont h0
  intro t ht htL
  by_cases hreg : M (a t) ≤ 5 ∨ 5/4 ≤ M (a t) - a t
  · exact inter11_regular hf (h0.trans_lt hD) hW1 ht htL
      (hs.inter11_back_mono hx hy hl hr ht hreg)
  push_neg at hreg
  obtain ⟨hat,hkt⟩ := hs.inter11_back hx hy hl hr ht
  have hhigh : 1 ≤ (α-1)*(M (a t))^2 :=
    hs.inter11_high ha hp hx hy hat hS hl hkt hx' heq htL hreg.1.le hreg.2.le
  have hcap := hc (a t) ⟨hx.le.trans hat.1,hat.2⟩
  have hg : α-1 < N*g t :=
    inter11_high_rate hN (gaussianM_pos hs.law c _) hhigh hcap
  rcases hW with e|⟨he,hq1,e⟩
  · exact inter11_cross_compare hb hW1 hf (g := g) (fun _ => rfl) hpos hupper
      (h0.trans_lt hD) ht htL (Or.inr (by rw [e];exact hg))
  have hgt : 0 < g t := pos_of_mul_pos_right (hb.trans hg) (zero_le_one.trans hN)
  refine ⟨mul_pos (hpos t ht) hgt,?_⟩
  intro z hz hzL
  have hzq : z ∈ Icc 0 q := ⟨hz.1,hz.2.trans ht.2⟩
  obtain ⟨haz,hkz⟩ := hs.inter11_back hx hy hl hr hzq
  have hrt : a z ≤ a t := by
    apply (backMap_strict hs.law c).le_iff_le.mp
    exact hkz.trans_le ((add_le_add_right hz.2 _).trans_eq hkt.symm)
  have hc3 : deriv M (a t) < 2/3 := by
    rw [he] at hcap
    unfold M
    linarith only [hcap]
  have hcomp : g z ≤ W*g t := by
    rw [e]
    exact inter11_near_ratio hs.law hx hy hr hq1 hM haz.1 hrt hat.2 hhigh hc3
  change f z*g z ≤ W*(f t*g t)
  rw [mul_left_comm W]
  exact (mul_le_mul_of_nonneg_left hcomp (hpos _ hzq).le).trans
    (mul_le_mul_of_nonneg_right (hzL.trans htL) (mul_pos (zero_lt_one.trans_le hW1) hgt).le)

end Selection
