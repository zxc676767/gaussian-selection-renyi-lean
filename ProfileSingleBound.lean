import ProfileTinyExclusion
import MomentShortIntegral

/-! A bounded witness to failure of the differential inequality when the middle
mass occurs once. The three-label Fisher bound suffices without a tail bound. -/
noncomputable section
open Real
namespace Selection

theorem profile_single_radius {q β M : ℝ} (hq : 1 < q) (hβ : 0.1 ≤ β)
    (h : profileRegion (2/3) β (profileFactor 1 q) (profileCut 1) M) :
    M^2 < 19.1 := by
  have hβ0 : 0 < β := by linarith
  have hW : 1.54 ≤ profileFactor 1 q := by
    rw [profileFactor, if_pos rfl]
    linarith
  rcases h with h|h
  · have h1 := div_le_div_of_nonneg_left hβ0.le (by norm_num : (0:ℝ) < 1.54) hW
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.54)] at h1
    have h2 : 0.035 ≤ β - β / profileFactor 1 q := by linarith only [h1, hβ]
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg M), h]
  rw [profileCut, if_pos rfl] at h
  linarith only [h, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 0.1) hβ]

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

theorem PriceSolution.profile_single_witness (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : (middleLabels (positiveSupport u) i j).card = 1)
    (hn : (positiveSupport u).card = 3)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hlarge : 1 < q)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let M := gaussianM u c
    let J := gaussianJ u c
    ∃ s ∈ Set.Icc 0 (x+y), s < 8.75 ∧ (M s)^2 < 19.1 ∧
      2*(deriv M s)^2 ≤ M s * deriv (deriv M) s ∧
      J (-s) * ((M s)^2-deriv M s) * ((M s)^2-2*deriv M s) <
        M s * shortThirdCap u c (-s) := by
  intro M J
  have ha : 1 < α := by linarith
  have hfail : ¬profileBound M (1 - 1 / ((positiveSupport u).card : ℝ)) (α-1)
      (profileFactor (middleLabels (positiveSupport u) i j).card q)
      (profileCut (middleLabels (positiveSupport u) i j).card) (x+y) := fun h =>
    hs.profile_exclusion ha ha' hc hT hi hj (by omega) hb hp hq hx hy hc0 hc1 hc2
      h1 h2 h3 hM (by intro h'; omega) h hmin
  have hC : 1 - 1 / ((positiveSupport u).card : ℝ) = 2/3 := by rw [hn]; norm_num
  rw [hC, hm] at hfail
  unfold profileBound at hfail
  push_neg at hfail
  obtain ⟨s,hs',hreg,hbad⟩ := hfail
  have hu := profile_single_radius hlarge (by linarith : 0.1 ≤ α-1) hreg
  have hu' : M s < 4.375 := by nlinarith only [hu]
  have hv : s/2 ≤ M s := hs.half_gap s
  exact ⟨s,hs',by linarith only [hv,hu'],hu,hbad,
    lt_of_not_ge (fun h => (not_lt_of_ge hbad) (short_cut_region hs.law c s h))⟩

end Selection
