import ConeOrder
import ConeLabels
import ConeNumeric
import NonregularCancel

/-! No gap-size restriction remains for three labels at a high final
score. The crossing and profile conditions are still required. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ} {i j : Fin n}
  {p q x y b S U V : ℝ}

theorem PriceSolution.single_profile_exclusion (hs : PriceSolution α h u c)
    (ha : 1 < α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hn : (positiveSupport u).card = 3)
    (hb : 0 < b) (hS : 0 < S) (hU : 0 < U) (hV : 0 < V)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p ∧ deriv (gaussianJ u c) (c i) = u i*U)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b ∧
      deriv (gaussianJ u c) (c k) = u k*S)
    (h3 : u j = b*exp (-q) ∧ deriv (gaussianJ u c) (c j) = u j*V)
    (hM : 5 ≤ gaussianM u c (x+y))
    {a f : ℝ → ℝ} {z P Λ : ℝ} (hΛ : Λ = T*(α-1)*b^(α-1)) (hd : 1 < Λ*S)
    (ha0 : a (-p) = 0) (ha1 : a 0 = x) (ha2 : a q = x+y)
    (hdiff : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-((α-1)*t)) / S) t)
    (h0 : f 0 = 1) (hB : Λ*S ≤ f (-p))
    (hf0 : f (-p) = S*exp ((α-1)*(-p))/U) (hf1 : f q = S*exp ((α-1)*q)/V)
    (hcont : ContinuousOn f (Icc (-p) 0))
    (hf : p ≤ 0.131 → ConvexOn ℝ (Icc (-p) 0) f)
    (hz : 0 ≤ z) (hz' : z ≤ q) (hP : 0 < P) (hfb : f z = Λ*S)
    (hl : ∀ t ∈ Icc 0 z, f t ≤ Λ*S ∧ ∃ w ≤ P, HasDerivAt f w t)
    (hr : ∀ t ∈ Icc z q, Λ*S ≤ f t ∧ ∃ w, P ≤ (1+0.54*q)*w ∧ HasDerivAt f w t) :
    ¬IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
  by_cases hcase : q ≤ 16 ∨ 0.1 ≤ x
  · exact hs.single_exclude ha ha' hc hT hi hj hn hcase hb hS hU hV hp hq hx hy hc0 hc1 hc2
      h1 h2 h3 hM hΛ hd ha1 ha2 (fun t h => hdiff t ⟨by linarith [h.1],h.2⟩)
      h0 hB hf0 hf1 hz hz' hP hfb hl hr
  push_neg at hcase
  obtain ⟨hq',hx'⟩ := hcase
  intro hmin
  have hij : u i ≠ u j := by
    rw [h1.1,h3.1]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  have hne : i ≠ j := fun e => hij (congrArg u e)
  have hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = 1 := by
    have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hn] at hg
    norm_num at hg
    linarith
  obtain ⟨hp₀,hp₁,hSx,hyq,hVq⟩ := cone_labels hs hi hj hn hc hc0 hc1 hc2 hb hx hx'.le
    hy hq'.le h1.1 h2 h3 hM
  have htop := hc i hi
  rw [hc0,h1.1,endpoint_power hb] at htop
  have he : (α-1)*x = Λ*(exp ((α-1)*p) - 1) := by
    rw [hΛ]
    linarith only [congrArg ((α-1)*·) htop,congrArg ((α-1)*·) hc1]
  have hbot := hc j hj
  rw [hc2,h3.1,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    rw [hΛ]
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have hd' : 0 < Λ*S-1 := sub_pos.mpr hd
  have hb' := sub_pos.mpr ha
  have hw : 1-exp (-((α-1)*q)) = y/x*(exp ((α-1)*p)-1) := by
    apply mul_left_cancel₀ (show Λ ≠ 0 by rw [hΛ]; positivity)
    rw [← hy',mul_left_comm Λ,← he]
    field_simp
    ring
  have hzq := Profiles.cone_order hx hx'.le hy hyq hb' hq'.le hp hp₁ hw
  have hA := Profiles.cone_final hy hV hS hb' hd hzq hVq hy'
  rw [← hf1] at hA
  have hD := Profiles.nonreg_middle_small hb' hp hx hS hd he hp₀ hSx
  have hc' := Profiles.chordMean_zero (a := a) (Λ := Λ) hb' hS (neg_nonpos.mpr hp.le)
    hcont (fun t h => hdiff t ⟨h.1,by linarith [h.2]⟩) (by simpa [ha0,ha1] using he)
  have hL := Profiles.weightedLeftDefect (d := Λ*S-1) hb' hp h0 hcont
    (hf (by linarith)) (by simpa only [show 1+(Λ*S-1) = Λ*S by ring] using hc')
  rw [show 1+(Λ*S-1) = Λ*S by ring] at hL
  have hB' := Profiles.nonreg_left_small hb' ha' hp hd' hL
  have hlt := Profiles.cone_numeric hx hx'.le hy hq'.le hyq ha' hp.le hp₁ hD hA hB'
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  have hdiag := hs.tangent_defects ha hmin hc hi hj hne hcard hb hS hU hV
    (by norm_num) hT hij htang h1 h2 h3
  dsimp only at hdiag
  rw [← hΛ,← hf0,← hf1,div_one] at hdiag
  exact (not_le_of_gt hlt) hdiag

end Selection
