import Sharp9Interval

/-! At the exact order the margin has a double zero. This module
uses pointwise differentiation of the first derivative at the tie. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

variable {J G : ℝ → ℝ} {g E : ℝ}

theorem sharp9_local_positive (h0 : J 0 = 0) (h1 : G 0 = 0)
    (hd : ∀ t, HasDerivAt J (G t) t) (he : HasDerivAt G E 0) (hp : 0 < E) :
    ∃ r > (0:ℝ), ∀ x ∈ Ioo (-r) r, x ≠ 0 → 0 < J x := by
  have h := (hasDerivAt_iff_tendsto_slope.mp he).eventually (lt_mem_nhds hp)
  obtain ⟨r,hr,hx⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have hs (t : ℝ) (ht : t ∈ Ioo (-r) r) (hne : t ≠ 0) : 0 < G t/t := by
    have ht' : dist t 0 < r := by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr ht
    have hl : 0 < slope G 0 t := hx ht' hne
    rwa [slope_def_field,h1,sub_zero,sub_zero] at hl
  refine ⟨r,hr,?_⟩
  intro x hxt hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope J G hl
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hh := hs t ⟨hxt.1.trans ht.1,ht.2.trans hr⟩ ht.2.ne
    rw [lt_div_iff_of_neg ht.2,zero_mul,he,div_lt_iff₀ (sub_pos.mpr hl),zero_mul,h0] at hh
    linarith only [hh]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope J G hl
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hh := hs t ⟨(neg_neg_of_pos hr).trans ht.1,ht.2.trans hxt.2⟩ ht.1.ne'
  rw [lt_div_iff₀ ht.1,zero_mul,he,lt_div_iff₀ (sub_pos.mpr hl),zero_mul,h0] at hh
  linarith only [hh]

def sharp9Prime (J : ℝ → ℝ) (g κ t : ℝ) :=
  (J t * deriv (deriv (deriv J)) t +
    (1-2*g) * (deriv J t * deriv (deriv J) t)) * (1-κ*t^2/2) +
    κ*(J t * deriv J t + (1+g)*t*(deriv J t)^2)

def sharp9Curvature (g κ B C D E : ℝ) :=
  E/3 + (2-2*g)*B*D + (1-2*g)*C^2 + κ*((2+g)*B^2+C/3)

theorem sharp9_margin_deriv (hd : Differentiable ℝ J)
    (hd2 : Differentiable ℝ (deriv J)) (hd3 : Differentiable ℝ (deriv (deriv J)))
    (β κ t : ℝ) :
    HasDerivAt (tiltMargin J β κ) (sharp9Prime J (1-β) κ t) t := by
  have h1 := (hd t).hasDerivAt
  have h2 := (hd2 t).hasDerivAt
  have h3 := (hd3 t).hasDerivAt
  have h4 := ((((hasDerivAt_id' t).pow 2).const_mul κ).div_const 2).const_sub (1:ℝ)
  convert ((((h1.mul h3).sub ((h2.pow 2).const_mul (1-β))).mul h4).add
    (((hasDerivAt_id' t).const_mul κ).mul (h1.mul h2))) using 1
  unfold sharp9Prime
  norm_num
  ring

theorem sharp9_prime_deriv (hd : Differentiable ℝ J)
    (hd2 : Differentiable ℝ (deriv J)) (hd3 : Differentiable ℝ (deriv (deriv J)))
    (h0 : J 0 = 1/3) (h4 : HasDerivAt (deriv (deriv (deriv J))) E 0) (g κ : ℝ) :
    HasDerivAt (sharp9Prime J g κ)
      (sharp9Curvature g κ (deriv J 0) (deriv (deriv J) 0) (deriv (deriv (deriv J)) 0) E) 0 := by
  have h1 := (hd 0).hasDerivAt
  have h2 := (hd2 0).hasDerivAt
  have h3 := (hd3 0).hasDerivAt
  have hi := hasDerivAt_id' (0:ℝ)
  have hw := (((hi.pow 2).const_mul κ).div_const 2).const_sub (1:ℝ)
  convert ((((h1.mul h4).add ((h2.mul h3).const_mul (1-2*g))).mul hw).add
    (((h1.mul h2).add ((hi.const_mul (1+g)).mul (h2.pow 2))).const_mul κ)) using 1
  unfold sharp9Curvature
  rw [h0]
  norm_num
  ring

theorem sharp9_margin_local (hd : Differentiable ℝ J)
    (hd2 : Differentiable ℝ (deriv J)) (hd3 : Differentiable ℝ (deriv (deriv J)))
    (h0 : J 0 = 1/3) (h4 : HasDerivAt (deriv (deriv (deriv J))) E 0)
    (hA : deriv (deriv J) 0/3 = (1-β)*(deriv J 0)^2)
    (hB : deriv (deriv (deriv J)) 0/3 +
      (1-2*(1-β))*deriv J 0 * deriv (deriv J) 0 + κ*deriv J 0/3 = 0)
    (hC : 0 < sharp9Curvature (1-β) κ (deriv J 0) (deriv (deriv J) 0)
      (deriv (deriv (deriv J)) 0) E) :
    ∃ r > (0:ℝ), ∀ t ∈ Ioo (-r) r, 0 ≤ tiltMargin J β κ t := by
  have h : tiltMargin J β κ 0 = 0 := by
    simp only [tiltMargin,h0]
    linarith only [hA]
  have h' : sharp9Prime J (1-β) κ 0 = 0 := by
    simp only [sharp9Prime,h0]
    linarith only [hB]
  obtain ⟨r,hr,hs⟩ := sharp9_local_positive h h' (sharp9_margin_deriv hd hd2 hd3 β κ)
    (sharp9_prime_deriv hd hd2 hd3 h0 h4 _ _) hC
  refine ⟨r,hr,?_⟩
  intro t ht
  rcases eq_or_ne t 0 with rfl|hne
  · exact h.ge
  exact (hs t ht hne).le

end Selection
