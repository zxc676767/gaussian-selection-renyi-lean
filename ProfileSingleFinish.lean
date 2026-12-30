import ProfileSingleGeometry
import ProfileSingleNumeric
import ProfileSingleBound

/-! Endpoint reduction for a single middle mass and a common, bounded
differential obstruction for every positive multiplicity. -/
noncomputable section
open Real
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

omit [NeZero n] in
theorem PriceSolution.profile_single_long (hs : PriceSolution α h u c)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1))
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : (middleLabels (positiveSupport u) i j).card = 1)
    (hn : (positiveSupport u).card = 3)
    (hb : 0 < b) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hal : 1.1 ≤ α) : 1 < q := by
  have hne : i ≠ j := by intro e; subst j; linarith
  obtain ⟨hl,hr,_,_,_⟩ := profile_labels hs hi hj hne (by omega) hb hc hc0 hc1 hc2 h1 h2 h3
  by_contra! huq
  obtain ⟨h5,hye,hpl,hpl',hqu⟩ := hs.profile_single_geometry (mem_positiveSupport.mp hj)
    hn hx hy hc2 hM huq hl hr
  have htop := hc i hi
  have hbot := hc j hj
  rw [hc0,h1,endpoint_power hb] at htop
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  let U := T * b^(α-1)
  have hX : U*(exp ((α-1)*p)-1) = x := by unfold U; linarith only [htop,hc1]
  have hY : U*(1-exp (-((α-1)*q))) = y := by unfold U; linarith only [hbot,hc1]
  apply profile_single_impossible h5 hy hye hq (by linarith : 0.1 ≤ α-1) hM hpl hpl' hqu
  rw [← hX,← hY]
  ring

theorem PriceSolution.profile_residual_witness (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (htail : 2 ≤ (middleLabels (positiveSupport u) i j).card →
      gaussianM u c (x+y) - (x+y) ≤ 5/4)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let M := gaussianM u c
    let J := gaussianJ u c
    1 < q ∧ ∃ s ∈ Set.Icc 0 (x+y), s < 8.75 ∧ (M s)^2 < 19.1 ∧
      2*(deriv M s)^2 ≤ M s * deriv (deriv M) s ∧
      J (-s) * ((M s)^2-deriv M s) * ((M s)^2-2*deriv M s) <
        M s * shortThirdCap u c (-s) := by
  intro M J
  by_cases hm' : 2 ≤ (middleLabels (positiveSupport u) i j).card
  · obtain ⟨hbig,s,hs0,hs1,hs2,hs3,hs4,_⟩ := hs.profile_short_witness hal ha' hc hT
      hi hj hm' hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3 hM (htail hm') hmin
    exact ⟨hbig,s,hs0,by linarith only [hs1],by linarith only [hs2],hs3,
      hs4.trans_lt (mul_lt_mul_of_pos_left (gaussianJ_third_cuts hs.law c (-s))
        (gaussianM_pos hs.law c s))⟩
  have hN : (middleLabels (positiveSupport u) i j).card = 1 := by omega
  have hne : i ≠ j := by intro e; subst j; linarith
  have hn : (positiveSupport u).card = 3 := by
    have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
    norm_num at hg
    exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
  have hlarge := hs.profile_single_long hc hi hj hN hn hb hq hx hy hc0 hc1 hc2 h1 h2 h3 hM hal
  exact ⟨hlarge,hs.profile_single_witness hal ha' hc hT hi hj hN hn hb hp hq hx hy
    hc0 hc1 hc2 h1 h2 h3 hM hlarge hmin⟩

end Selection
