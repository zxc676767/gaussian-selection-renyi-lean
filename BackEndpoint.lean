import BackMap
import BackAnalytic
import BackLabels
import ConeBridge

/-! Reduce the diagonal obstruction for all middle multiplicities to
inequalities in the actual Gaussian score and its first derivative. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

theorem PriceSolution.score_exclusion (hs : PriceSolution α h u c)
    (ha : 1 < α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (ht : 2 ≤ (middleLabels (positiveSupport u) i j).card → gaussianM u c (x+y) - (x+y) ≤ 5/4) :
    let N := (middleLabels (positiveSupport u) i j).card
    let M := gaussianM u c
    let a := backMap u c x
    let f := scoreCurve u c (α-1) x a
    let D := fun t => f t * (α-1 - deriv M (a t) / (M (a t))^2)
    let L := T*(α-1)*b^(α-1)*M x
    1 < L → L ≤ f (-p) →
    (p ≤ (if N = 1 then 0.131 else 0.57) → ConvexOn ℝ (Icc (-p) 0) f) →
    ∀ z P : ℝ, 0 ≤ z → z ≤ q → 0 < P → f z = L →
    (∀ t ∈ Icc 0 z, f t ≤ L ∧ D t ≤ P) →
    (∀ t ∈ Icc z q, L ≤ f t ∧ P ≤ (1+(if N = 1 then 0.54 else 11)*q)*D t) →
    ¬IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
  intro N M a f D L hd hB hf z P hz hz' hP hfb hl hr
  have hne : i ≠ j := by intro e; subst j; linarith
  obtain ⟨hpx,hqy,hU₀,hS₀,hV₀⟩ :=
    profile_labels hs hi hj hne hm hb hc hc0 hc1 hc2 h1 h2 h3
  have hU : 0 < M 0 := gaussianM_pos hs.law c _
  have hV : 0 < M (x+y) := gaussianM_pos hs.law c _
  have hS : 0 < M x := gaussianM_pos hs.law c _
  have ha0 : a (-p) = 0 := backMap_at hs.law c x _ _ (by
    rw [logGap_zero _ (gaussianJ_pos hs.law c 0),hpx,neg_add_cancel])
  have ha1 : a 0 = x := backMap_at hs.law c x _ _ (by rw [zero_add])
  have ha2 : a q = x+y := backMap_at hs.law c x _ _ (by linarith only [hqy])
  have hdiff (t : ℝ) (h : t ∈ Icc (-p) q) :
      HasDerivAt a (f t * exp (-((α-1)*t)) / M x) t ∧ HasDerivAt f (D t) t :=
    scoreCurve_back hs.law c (α-1) x a t (backMap_deriv hs.law c hx hy hpx hqy t h)
  have h0 : f 0 = 1 := by
    change M x * exp ((α-1)*0) / M (a 0) = 1
    rw [ha1,mul_zero,exp_zero,mul_one,div_self hS.ne']
  have hf0 : f (-p) = M x*exp ((α-1)*(-p))/M 0 := by
    change M x * exp ((α-1)*(-p)) / M (a (-p)) = _
    rw [ha0]
  have hf1 : f q = M x*exp ((α-1)*q)/M (x+y) := by
    change M x * exp ((α-1)*q) / M (a q) = _
    rw [ha2]
  have hcont : ContinuousOn f (Icc (-p) 0) := fun t h =>
    (hdiff t ⟨h.1,h.2.trans hq.le⟩).2.continuousAt.continuousWithinAt
  have hl' (t : ℝ) (h : t ∈ Icc 0 z) : f t ≤ L ∧ ∃ w ≤ P, HasDerivAt f w t :=
    ⟨(hl t h).1,D t,(hl t h).2,
      (hdiff t ⟨(neg_nonpos.mpr hp.le).trans h.1,h.2.trans hz'⟩).2⟩
  have hr' (t : ℝ) (h : t ∈ Icc z q) : L ≤ f t ∧
      ∃ w, P ≤ (1+(if N = 1 then 0.54 else 11)*q)*w ∧ HasDerivAt f w t :=
    ⟨(hr t h).1,D t,(hr t h).2,
      (hdiff t ⟨(neg_nonpos.mpr hp.le).trans (hz.trans h.1),h.2⟩).2⟩
  by_cases hN : N = 1
  · rw [if_pos hN] at hf
    simp only [if_pos hN] at hr'
    have hn : (positiveSupport u).card = 3 := by
      have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
      change (middleLabels (positiveSupport u) i j).card = 1 at hN
      simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
      norm_num at hg
      exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
    exact hs.single_profile_exclusion ha ha' hc hT hi hj hn hb hS hU hV hp hq hx hy hc0 hc1 hc2
      ⟨h1,hU₀⟩ hS₀ ⟨h3,hV₀⟩ hM rfl hd ha0 ha1 ha2 (fun t h => (hdiff t h).1)
      h0 hB hf0 hf1 hcont hf hz hz' hP hfb hl' hr'
  rw [if_neg hN] at hf
  simp only [if_neg hN] at hr'
  have hN' : 2 ≤ (middleLabels (positiveSupport u) i j).card := by
    change 0 < N at hm
    change 2 ≤ N
    omega
  exact hs.nonregular_exclude ha ha' hc hT hi hj rfl (by exact_mod_cast hN') hb hS hU hV
    hp hq hx hy hc0 hc1 hc2 ⟨h1,hU₀⟩ hS₀ ⟨h3,hV₀⟩ hM (ht hN') rfl hd ha0 ha1 ha2
    (fun t h => (hdiff t h).1) h0 hB hf0 hf1 hcont hf hz hz' hP hfb hl' hr'

end Selection

