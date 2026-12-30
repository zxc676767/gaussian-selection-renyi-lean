import Gap8AsymTest

/-! Quantitative differential estimate on the whole high-score part
of a short contact. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def gap8Adjust (m d : ℝ) := m*d^2+8*d-2*gap8C d

theorem gap8_five_scalar {m l : ℝ} (hm : 5 ≤ m) (hl : l ≤ m) (t : ℝ) :
    let a := millsL t-l
    let d := m-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 7/4 +
      (gap8Adjust m d*millsL t+(-(gap8Adjust m d)*m-0.24)) ≤
      m*a^3+(4-m*d)*a^2-gap8B d-2*gap8C d*a := by
  dsimp only [gap8Adjust]
  have hm0 : 0 ≤ m := by linarith only [hm]
  linear_combination gap8_five_correction hm t + gap8_asym_cost (m-l) +
    2*mul_nonneg (mul_nonneg hm0 (sub_nonneg.mpr hl)) (sq_nonneg (millsL t-m))

variable {n : ℕ} {p v : Fin n → ℝ} {x α h : ℝ}

theorem gap8_five (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 5 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/100 ≤ 2*(deriv (gaussianM p v) x)^2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m;linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap8_five_mode hp hv ht hx hm hy hz0 hz
  have hl := localCut_mode_bound hp v x z hz.symm.le
  have hs := gap8_asym_test hv hz hle hm hl hd
  have hb := ((gap8_q_bound p v x).scale hm0).add hs
  let C := gap8Adjust m (m-millsL z)
  have he := (gap8_objective_value hp v x).add
    (((gap8_value_ell hp v x).scale C).add (gap8_value hp v x (-C*m-0.24)))
  have hval := fun hb => Gap8Bound.value hb hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [C,m,gap8Objective,gap8Third,millsQ]
    rw [gap8_sharp_algebra,add_assoc]
    exact add_le_add le_rfl (gap8_five_scalar hm hl t)))
  unfold m at h
  linarith only [h,sq_nonneg (deriv (gaussianM p v) x-1)]

theorem PriceSolution.gap8_five_compact (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    ∃ t : ℝ, 0 < t ∧ t < 10 ∧ m t < 5 ∧ 1/10 ≤ β*(m t)^2 ∧ β*(m t)^2 < 1 ∧
      deriv m t = β*(m t)^2 ∧ log (1+β*t*m t)/β ≤ logGap J t ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t ∧
      J (-t) * (m t)^3 * (1-β) * (1-2*β) ≤ deriv (deriv (deriv J)) (-t) ∧
      deriv (deriv (deriv J)) (-t) < shortThirdCap p v (-t) ∧
      shortThirdCap p v (-t) ≤ 297/1000 := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  intro m J β
  obtain ⟨t,ht,_,hu,hr,he,hlog,hfail,hcap⟩ := hs.four_tight ha h4
  have hmt : m t < 5 := by
    by_contra! hm
    have hy : 5/4 < m t-t := hr.resolve_left (fun h => not_lt_of_ge hm h.1)
    have hhi := gap8_five hs.law (fun i hi => (hv i hi).1) hs.top ht.le hm hy.le
    linarith only [hfail,hhi]
  have ht' : t < 10 := by
    rcases hr with h|h
    · exact h.2
    change 5/4 < m t-t at h
    linarith only [h,hmt]
  exact ⟨t,ht,ht',hmt,(hs.near_curvature ht.le).trans_eq he,hu,he,hlog,hfail,hcap⟩

end Selection

