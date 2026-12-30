import BackEndpoint
import FisherHull
import ProfileCriterion

/-! An exclusion theorem with no input about a crossing, derivative ratio,
endpoint sign, inverse profile or prefix convexity. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h T η : ℝ}
  {i j : Fin n} {b p q x y : ℝ}

def profileFactor (N : ℕ) (q : ℝ) : ℝ :=
  1 + (if N = 1 then 0.54 else 11)*q

def profileCut (N : ℕ) : ℝ := if N = 1 then 0.131 else 0.57

theorem profileFactor_gt (N : ℕ) (hq : 0 < q) : 1 < profileFactor N q := by
  unfold profileFactor
  apply lt_add_of_pos_right
  exact mul_pos (by split <;> norm_num) hq

omit [NeZero n] in
theorem profile_fisher_cap (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hij : i ≠ j) (hcj : c j = -(x+y)) :
    ∀ s ∈ Icc 0 (x+y), deriv (gaussianM u c) s <
      1 - 1 / ((positiveSupport u).card : ℝ) := by
  have hn : 2 ≤ (positiveSupport u).card :=
    Finset.one_lt_card.mpr ⟨i,hi,j,hj,hij⟩
  intro s hs
  have hx : c j ≤ -s := hcj.trans_le (neg_le_neg hs.2)
  simpa only [neg_neg] using (gaussianM_fisher hu hn (mem_positiveSupport.mp hj) hx).2

theorem PriceSolution.profile_exclusion (hs : PriceSolution α h u c)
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
    (ht : 2 ≤ (middleLabels (positiveSupport u) i j).card → gaussianM u c (x+y) - (x+y) ≤ 5/4)
    (hbound : let N := (middleLabels (positiveSupport u) i j).card
              profileBound (gaussianM u c) (1 - 1 / ((positiveSupport u).card : ℝ))
                (α-1) (profileFactor N q) (profileCut N) (x+y)) :
    ¬IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u := by
  have hne : i ≠ j := by intro e; subst j; linarith
  let N := (middleLabels (positiveSupport u) i j).card
  obtain ⟨hl,hr,_,_,_⟩ :=
    profile_labels hs hi hj hne hm hb hc hc0 hc1 hc2 h1 h2 h3
  have htop := hc i hi
  have hbot := hc j hj
  rw [hc0,h1,endpoint_power hb] at htop
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  let Λ := T*(α-1)*b^(α-1)
  have hx' : (α-1)*x = Λ*(exp ((α-1)*p) - 1) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) htop,congrArg ((α-1)*·) hc1]
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  obtain ⟨hm',hB,_,hf,z,P,hz,hz',hP,he,hL,hR⟩ := profile_criterion hs.law hx hy hp hq
    (sub_pos.mpr ha) (profileFactor_gt N hq).le hl hr hx' hy'
    (profile_fisher_cap hs.law hi hj hne hc2) hbound
  exact hs.score_exclusion ha ha' hc hT hi hj hm hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3 hM ht
    hm' hB.le hf z P hz hz' hP he hL hR

end Selection
