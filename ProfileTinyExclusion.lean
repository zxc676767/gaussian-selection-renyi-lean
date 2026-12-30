import ProfileTiny
import BackEndpoint
import ProfileExclusion

/-! A direct nonregular branch with no hypotheses about the differential
inequality, profile shape, or signs of the endpoint defects. -/
noncomputable section
open Real
namespace Selection

theorem profile_tiny_ratio {β q y S V Λ : ℝ} (hb : 0.1 ≤ β) (hb' : β ≤ 1/4)
    (hy : 0 < y) (hq : 0 < q) (huq : q ≤ 1) (hS : 0 < S) (hV : 0 < V) (hΛ : 0 < Λ)
    (hyq : y ≤ 0.21*q) (hSq : y*S ≤ q) (hVq : y*V ≤ q+y^2/2)
    (he : β*y = Λ*(1-exp (-(β*q)))) :
    Λ*S-1 ≤ (β*q)/2*(Λ*S) ∧
    0.26*(β*q)*(Λ*S) ≤ S*exp (β*q)/V - Λ*S := by
  let z := β*q
  have hb0 : 0 < β := by linarith
  have hz : 0 < z := mul_pos hb0 hq
  have hz' : z ≤ 1/4 :=
    (mul_le_mul hb' huq hq.le (by norm_num)).trans_eq (mul_one _)
  obtain ⟨h1,h2⟩ := profile_tiny_exp hz
  constructor
  · have hh : Λ*(1-exp (-z))*S ≤ z := by
      unfold z
      rw [← he, mul_assoc]
      exact mul_le_mul_of_nonneg_left hSq hb0.le
    apply le_of_mul_le_mul_left _ hz
    change z * (Λ*S-1) ≤ z * (z/2*(Λ*S))
    linarith only [hh, mul_le_mul_of_nonneg_left h2 (mul_pos hΛ hS).le]
  have hys : β*y^2/2 ≤ 0.221*z^2 := by
    unfold z
    have hw := pow_le_pow_left₀ hy.le hyq 2
    linarith only [mul_le_mul_of_nonneg_left hw hb0.le,
      mul_le_mul_of_nonneg_right hb (mul_pos hb0 (sq_pos_of_pos hq)).le, mul_pos hb0 (sq_pos_of_pos hq)]
  have hqv : β*y*V ≤ z + 0.221*z^2 := by
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hVq hb0.le).trans
    unfold z at *
    linarith only [hys]
  have hzv : (1+0.26*z)*β*y*V ≤ exp z - 1 := by
    have hw := mul_le_mul_of_nonneg_left hqv (show 0 ≤ 1+0.26*z by linarith)
    linarith only [h1,hw,mul_le_mul_of_nonneg_right hz' (sq_nonneg z),sq_nonneg z]
  have hL : (1+0.26*z)*Λ*V ≤ exp z := by
    apply le_of_mul_le_mul_left _ (mul_pos hb0 hy)
    have ht : β*y*exp z = Λ*(exp z-1) := by
      rw [he]
      unfold z
      rw [mul_assoc, sub_mul, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hzv hΛ.le]
  rw [le_sub_iff_add_le, le_div_iff₀ hV]
  change (0.26*z*(Λ*S)+Λ*S)*V ≤ S*exp z
  linarith only [mul_le_mul_of_nonneg_left hL hS.le]

theorem profile_tiny_numeric {β q r : ℝ} (hb : 0.1 ≤ β) (hb' : β ≤ 1/4)
    (hq : 0 < q) (huq : q ≤ 1) (hr : 0 < r) (hrq : 12*r ≤ q) :
    (1+r)^2 / 2 * (β*q/2) < exp ((1-β)*q) * (0.26*(β*q)) - r^2 := by
  have hq2 := sq_nonneg q
  have hb0 : 0 < β := by linarith
  have hr' : (1+r)^2 ≤ 1+0.18*q := by
    have h := pow_le_pow_left₀ (add_pos one_pos hr).le
      (show 1+r ≤ 1+q/12 by linarith) 2
    linarith only [h,mul_le_mul_of_nonneg_right huq hq.le,hq]
  have hE : 1+0.75*q ≤ exp ((1-β)*q) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right hb' hq.le]
  have hs : r^2 ≤ 0.07*β*q^2 := by
    have h := pow_le_pow_left₀ hr.le (show r ≤ q/12 by linarith) 2
    linarith only [h,mul_le_mul_of_nonneg_right hb hq2,hq2]
  linarith only [hs,mul_le_mul_of_nonneg_right hr' (mul_pos hb0 hq).le,
    mul_le_mul_of_nonneg_right hE (mul_pos hb0 hq).le,mul_pos hb0 hq,mul_nonneg hb0.le hq2]

theorem profile_tiny_defect {β p q y r S U V Λ m : ℝ} (hb : 0.1 ≤ β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hy : 0 < y) (hq : 0 < q) (huq : q ≤ 1) (hr : 0 < r) (hrq : 12*r ≤ q)
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hΛ : 0 < Λ) (hm : 2 ≤ m)
    (hyq : y ≤ 0.21*q) (hSq : y*S ≤ q) (hVq : y*V ≤ q+y^2/2)
    (he : β*y = Λ*(1-exp (-(β*q)))) :
    (1+r)^2*(Λ*S-1)/m < exp ((1-β)*q) * (S*exp (β*q)/V - Λ*S) +
      r^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) := by
  have hb0 : 0 < β := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨hd,hA⟩ := profile_tiny_ratio hb hb' hy hq huq hS hV hΛ hyq hSq hVq he
  have hD := mul_lt_mul_of_pos_right (profile_tiny_numeric hb hb' hq huq hr hrq) (mul_pos hΛ hS)
  have hB : -(Λ*S) ≤ exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) := by
    have h1 : exp (-((1-β)*p)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) hp.le))
    rw [mul_sub]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_pos hΛ hS).le,
      mul_pos (exp_pos (-((1-β)*p))) (div_pos (mul_pos hS (exp_pos (β*(-p)))) hU)]
  refine lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg (1+r))) hm0.le) ?_
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<2) hm) ?_
  linarith only [hD, mul_le_mul_of_nonneg_left hA (exp_pos ((1-β)*q)).le,
    mul_le_mul_of_nonneg_left hB (sq_nonneg r)]

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

theorem PriceSolution.profile_tiny_exclusion (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 2 ≤ (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 3.75 ≤ x+y) (huq : q ≤ 1) :
    ¬IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
  intro hmin
  have ha : 1 < α := by linarith
  have hne : i ≠ j := by intro e; subst j; linarith
  have hij : u i ≠ u j := by
    rw [h1,h3]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  have hm' : 0 < (middleLabels (positiveSupport u) i j).card := by omega
  obtain ⟨_,hr,hU,hS,hV⟩ :=
    profile_labels hs hi hj hne hm' hb hc hc0 hc1 hc2 h1 h2 h3
  obtain ⟨hyq,hsq,hvq⟩ := profile_tiny_geometry hs.law hx hy huq hM hr
  have hrq : 12*(y/x) ≤ q := by
    rw [← mul_div_assoc, div_le_iff₀ hx]
    have h3 : 3 ≤ x := by linarith only [hyq,hgap,huq]
    linarith only [mul_le_mul_of_nonneg_left h3 hq.le,hyq,hq]
  let Λ := T*(α-1)*b^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT (sub_pos.mpr ha)) (rpow_pos_of_pos hb _)
  have hbot := hc j hj
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  have hM' : (2:ℝ) ≤ (middleLabels (positiveSupport u) i j).card := by exact_mod_cast hm
  have hlt := profile_tiny_defect (by linarith : 0.1 ≤ α-1) ha' hp hy hq huq
    (div_pos hy hx) hrq (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0)
    (gaussianM_pos hs.law c (x+y)) hΛ hM' hyq hsq hvq hy'
  exact (not_le_of_gt hlt) (hs.tangent_defects ha hmin hc hi hj hne rfl hb
    (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
    (by linarith) hT hij htang ⟨h1,hU⟩ hS ⟨h3,hV⟩)

omit [NeZero n] in
theorem profile_short_radius {N : ℕ} {q β C M : ℝ} (hN : 2 ≤ N)
    (hq : 1 ≤ q) (hβ : 0.1 ≤ β) (hC : C ≤ 1)
    (h : profileRegion C β (profileFactor N q) (profileCut N) M) :
    M^2 < 11.14 := by
  have hβ0 : 0 < β := by linarith
  have hc : profileCut N = 0.57 := by rw [profileCut,if_neg (by omega : N ≠ 1)]
  have hW : 12 ≤ profileFactor N q := by
    rw [profileFactor,if_neg (by omega : N ≠ 1)]
    linarith
  rcases h with h|h
  · have h1 := div_le_div_of_nonneg_left hβ0.le (by norm_num : (0:ℝ) < 12) hW
    have h2 : 11/120 ≤ β - β / profileFactor N q := by linarith
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg M),h,hC]
  rw [hc] at h
  have h1 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 1/β + 2*0.57 by positivity)
  linarith only [h,h1, (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 0.1) hβ)]

theorem PriceSolution.profile_short_witness (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 2 ≤ (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (htail : gaussianM u c (x+y) - (x+y) ≤ 5/4)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let M := gaussianM u c
    let J := gaussianJ u c
    1 < q ∧ ∃ s ∈ Set.Icc 0 (x+y), s < 6.68 ∧ (M s)^2 < 11.14 ∧
      2*(deriv M s)^2 ≤ M s * deriv (deriv M) s ∧
      J (-s) * ((M s)^2-deriv M s) * ((M s)^2-2*deriv M s) ≤
        M s * deriv (deriv (deriv J)) (-s) ∧ deriv (deriv (deriv J)) (-s) < 1/3 := by
  intro M J
  have ha : 1 < α := by linarith
  have hgap : 3.75 ≤ x+y := by linarith only [hM,htail]
  have ht' : 1 < q := lt_of_not_ge fun hu =>
    hs.profile_tiny_exclusion hal ha' hc hT hi hj hm hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3
      hM hgap hu hmin
  refine ⟨ht',?_⟩
  let N := (middleLabels (positiveSupport u) i j).card
  let C := 1 - 1 / ((positiveSupport u).card : ℝ)
  have hfail : ¬profileBound M C (α-1) (profileFactor N q) (profileCut N) (x+y) := fun h =>
    hs.profile_exclusion ha ha' hc hT hi hj (by omega) hb hp hq hx hy hc0 hc1 hc2
      h1 h2 h3 hM (fun _ => htail) h hmin
  unfold profileBound at hfail
  push_neg at hfail
  obtain ⟨s,hs',hreg,hbad⟩ := hfail
  have hcap : C ≤ 1 := sub_le_self _ (by positivity)
  have hu := profile_short_radius hm ht'.le (by linarith : 0.1 ≤ α-1) hcap hreg
  have hu' : M s < 3.34 := by nlinarith only [hu]
  have hv : s/2 ≤ M s := hs.half_gap s
  exact ⟨s,hs',by linarith only [hv,hu'],hu,hbad,
    le_of_not_gt (fun h => (not_lt_of_ge hbad) ((short_moment_iff hs.law c s).mpr h)),
    gaussianJ_third_lt_third hs.law c _⟩

end Selection


