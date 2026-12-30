import PathPair
import PathMass
import PathPower
import PathVelocity

/-! Every tangent at a nonuniform law is realized within its entropy
fiber. The two compensating coordinates stay on the same inverse branch. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem path_face {n : ℕ} {p d : Fin n → ℝ} {i j : Fin n} {α : ℝ}
    (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j) (ha : 1 < α)
    (hd : ∑ k, d k = 0) (he : ∑ k, (p k)^(α-1)*d k = 0)
    (hz : ∀ k, p k = 0 → d k = 0) :
    ∃ u w : ℝ → Fin n → ℝ, u 0 = p ∧ w 0 = d ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = entropy α p ∧
        positiveSupport (u t) = positiveSupport p) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ k, HasDerivAt (fun z => u z k) (w t k) t) ∧
      (∀ k, ContinuousAt (fun z => w z k) 0) := by
  let f := fun t : ℝ => (∑ k, (p k)^α) -
    ∑ k ∈ (Finset.univ.erase i).erase j, (p k+t*d k)^α
  have hij : i ≠ j := fun e => hne (congrArg p e)
  obtain ⟨g,h0,hg,hgc,hg0⟩ := path_power hp hi hj hij ha he hz
  obtain ⟨a,b,ha0,hb0,hA,hB,hs⟩ :=
    path_solve hi hj hne ha (show velocityNear f 0 from ⟨g,hg,hgc⟩) h0 (d i+d j)
  obtain ⟨hu,hu',hf⟩ := path_mass hp hi hj hij ha hd hz ha0 hb0 hA.cont hB.cont hs
  obtain ⟨A,hA,hA'⟩ := hA
  obtain ⟨B,hB,hB'⟩ := hB
  have hgf : HasDerivAt f (g 0) 0 := hg.self_of_nhds
  rw [hg0] at hgf
  obtain ⟨hAt,hBt⟩ := pair_velocity hi hj hne ha ha0 hb0 hA.self_of_nhds hB.self_of_nhds hgf hs
  let u := fun t k => if k = i then a t else if k = j then b t else p k+t*d k
  let w := fun t k => if k = i then A t else if k = j then B t else d k
  refine ⟨u,w,hu,?_,hu',hf,?_,?_⟩
  · ext k
    by_cases h : k = i
    · simp [w,h,hAt]
    by_cases l : k = j
    · simp [w,h,l,hBt,hij.symm]
    simp [w,h,l]
  · filter_upwards [hA,hB] with t ht ht' k
    by_cases h : k = i
    · simpa only [u,w,if_pos h] using ht
    by_cases l : k = j
    · simpa only [u,w,if_neg h,if_pos l] using ht'
    simpa only [u,w,if_neg h,if_neg l,one_mul] using
      ((hasDerivAt_id' t).mul_const (d k)).const_add (p k)
  intro k
  by_cases h : k = i
  · simpa only [w,if_pos h] using hA'
  by_cases l : k = j
  · simpa only [w,if_neg h,if_pos l] using hB'
  simp only [w,if_neg h,if_neg l]
  exact continuousAt_const

end Selection
