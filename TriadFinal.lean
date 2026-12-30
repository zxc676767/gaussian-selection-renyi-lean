import PathEndpoint
import TriadGeometry
import TriadArea
import TriadLarge
import TriadDomination
import TriadSingle

/-! Exactly one middle label, conditional on the profile bounds. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b S U V m p q x y : ℝ}

omit [NeZero n] in
theorem single_endpoint_gap (hs : PriceSolution α h u c)
    (hj : j ∈ positiveSupport u) (hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = m)
    (hm : 0 < m) (hb : 0 < b)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1))
    (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q)) :
    logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q := by
  have hpos : 0 < ((middleLabels (positiveSupport u) i j).card : ℝ) := by linarith
  obtain ⟨k,hk⟩ := Finset.card_pos.mp
    (show 0 < (middleLabels (positiveSupport u) i j).card by exact_mod_cast hpos)
  have hk' := h2 k hk
  simp only [middleLabels,Finset.mem_erase] at hk
  have hmid := hs.mass k (mem_positiveSupport.mp hk.2.2)
  rw [hc k hk.2.2,hk',hc1] at hmid
  have hend := hs.mass j (mem_positiveSupport.mp hj)
  rw [h3,hc2] at hend
  have hj0 := (gaussianJ_pos hs.law c 0).ne'
  rw [logGap,logGap,← hend,← hmid,log_div hj0 (mul_pos hb (exp_pos _)).ne',
    log_div hj0 hb.ne',log_mul hb.ne' (exp_pos _).ne',log_exp]
  ring

theorem PriceSolution.single_exclude (hs : PriceSolution α h u c)
    (ha : 1 < α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hn : (positiveSupport u).card = 3) (hcase : q ≤ 16 ∨ 0.1 ≤ x)
    (hb : 0 < b) (hS : 0 < S) (hU : 0 < U) (hV : 0 < V)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p ∧ deriv (gaussianJ u c) (c i) = u i*U)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b ∧
      deriv (gaussianJ u c) (c k) = u k*S)
    (h3 : u j = b*exp (-q) ∧ deriv (gaussianJ u c) (c j) = u j*V)
    (hM : 5 ≤ gaussianM u c (x+y))
    {a f : ℝ → ℝ} {z P Λ : ℝ} (hΛ : Λ = T*(α-1)*b^(α-1)) (hd : 1 < Λ*S)
    (ha1 : a 0 = x) (ha2 : a q = x+y)
    (hdiff : ∀ t ∈ Icc 0 q, HasDerivAt a (f t * exp (-((α-1)*t)) / S) t)
    (h0 : f 0 = 1) (hB : Λ*S ≤ f (-p))
    (hf0 : f (-p) = S*exp ((α-1)*(-p))/U) (hf1 : f q = S*exp ((α-1)*q)/V)
    (hz : 0 ≤ z) (hz' : z ≤ q) (hP : 0 < P) (hfb : f z = Λ*S)
    (hl : ∀ t ∈ Icc 0 z, f t ≤ Λ*S ∧ ∃ w ≤ P, HasDerivAt f w t)
    (hr : ∀ t ∈ Icc z q, Λ*S ≤ f t ∧ ∃ w, P ≤ (1+0.54*q)*w ∧ HasDerivAt f w t) :
    ¬IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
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
  have he := single_endpoint_gap hs hj hcard (by norm_num) hb hc hc1 hc2 (fun k hk => (h2 k hk).1) h3.1
  have hbot := hc j hj
  rw [hc2,h3.1,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    rw [hΛ]
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have hd' : 0 < Λ*S-1 := sub_pos.mpr hd
  have hA := Profiles.deficit_general (K := 1+0.54*q) (by positivity) hz hz' hP
    (sub_pos.mpr ha) hS (by rw [ha1,ha2]; linarith only [hy']) hdiff h0 hfb hl hr
  have hlt : (1+y/x)^2*(Λ*S-1) < exp ((1-(α-1))*q)*(f q-Λ*S) := by
    rcases le_or_gt q 16 with hq'|hq'
    · obtain ⟨_,_,_,hv⟩ := hs.price
      have ht := triad_score_cap hs.law hn (v := c) (fun i hi => (hv i hi).1)
      obtain ⟨h₁,h₂,h₃⟩ := triad_geometry hs.law hn (mem_positiveSupport.mp hj) hx hy
        hc2 ht hM he hq'
      exact Profiles.single_gap hx hy h₁ h₂ h₃ ha' hd' hA
    exact triad_large_gap (hcase.resolve_left (not_le_of_gt hq')) hy hq'.le
      (score_gap_quadratic hs hx hy he) ha' hd' hA
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  have hdiag := hs.tangent_defects ha hmin hc hi hj hne hcard hb hS hU hV
    (by norm_num) hT hij htang h1 h2 h3
  dsimp only at hdiag
  rw [← hΛ,← hf0,← hf1,div_one] at hdiag
  exact (not_le_of_gt hlt) ((le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (sq_nonneg (y/x)) (exp_pos _).le) (sub_nonneg.mpr hB))).trans hdiag)

end Selection
