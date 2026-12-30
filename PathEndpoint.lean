import PathDefect
import NonregularExclusion

/-! Coupling the Gaussian diagonal obstruction to the nonregular
endpoint area estimate. Only the profile comparison remains external. -/
noncomputable section
open Real Set
namespace Selection

theorem endpoint_power {b β : ℝ} (hb : 0 < b) (z : ℝ) :
    (b*exp z)^β = b^β*exp (β*z) := by
  rw [mul_rpow hb.le (exp_pos _).le, Real.rpow_def_of_pos (exp_pos z),log_exp,mul_comm z]

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b S U V m p q x y : ℝ}

omit [NeZero n] in
theorem endpoint_gap (hs : PriceSolution α h u c)
    (hj : j ∈ positiveSupport u) (hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = m)
    (hm : 2 ≤ m) (hb : 0 < b)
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

theorem PriceSolution.nonregular_exclude (hs : PriceSolution α h u c)
    (ha : 1 < α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = m) (hm : 2 ≤ m)
    (hb : 0 < b) (hS : 0 < S) (hU : 0 < U) (hV : 0 < V)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p ∧ deriv (gaussianJ u c) (c i) = u i*U)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b ∧
      deriv (gaussianJ u c) (c k) = u k*S)
    (h3 : u j = b*exp (-q) ∧ deriv (gaussianJ u c) (c j) = u j*V)
    (hM : 5 ≤ gaussianM u c (x+y)) (ht : gaussianM u c (x+y) - (x+y) ≤ 5/4)
    {a f : ℝ → ℝ} {z P Λ : ℝ} (hΛ : Λ = T*(α-1)*b^(α-1)) (hd : 1 < Λ*S)
    (ha0 : a (-p) = 0) (ha1 : a 0 = x) (ha2 : a q = x+y)
    (hdiff : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-((α-1)*t)) / S) t)
    (h0 : f 0 = 1) (hB : Λ*S ≤ f (-p))
    (hf0 : f (-p) = S*exp ((α-1)*(-p))/U) (hf1 : f q = S*exp ((α-1)*q)/V)
    (hcont : ContinuousOn f (Icc (-p) 0)) (hf : p ≤ 0.57 → ConvexOn ℝ (Icc (-p) 0) f)
    (hz : 0 ≤ z) (hz' : z ≤ q) (hP : 0 < P) (hfb : f z = Λ*S)
    (hl : ∀ t ∈ Icc 0 z, f t ≤ Λ*S ∧ ∃ w ≤ P, HasDerivAt f w t)
    (hr : ∀ t ∈ Icc z q, Λ*S ≤ f t ∧ ∃ w, P ≤ (1+11*q)*w ∧ HasDerivAt f w t) :
    ¬IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
  intro hmin
  have he := endpoint_gap hs hj hcard hm hb hc hc1 hc2 (fun k hk => (h2 k hk).1) h3.1
  have htop := hc i hi
  have hbot := hc j hj
  rw [hc0,h1.1,endpoint_power hb] at htop
  rw [hc2,h3.1,endpoint_power hb,mul_neg] at hbot
  have hx' : (α-1)*x = Λ*(exp ((α-1)*p) - 1) := by
    rw [hΛ]
    linarith only [congrArg ((α-1)*·) htop,congrArg ((α-1)*·) hc1]
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    rw [hΛ]
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have hlt := Profiles.nonregularScoreExclusion hs.law c (sub_pos.mpr ha) ha' hp hq hx hy hS hd hm
    hM ht he hx' hy' ha0 ha1 ha2 hdiff h0 hB hcont hf hz hz' hP hfb hl hr
  rw [hf0,hf1,hΛ] at hlt
  have hij : u i ≠ u j := by
    rw [h1.1,h3.1]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  exact (not_le_of_gt hlt) (hs.tangent_defects ha hmin hc hi hj
    (fun h => hij (congrArg u h)) hcard hb hS hU hV (by linarith) hT hij htang h1 h2 h3)

end Selection
