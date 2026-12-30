import PathFace

/-! Split two equal positive coordinates while adjusting a smaller one.
The falling coordinate has exactly unit speed on the entire arc. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h : ℝ}

theorem top_arc {i j k : Fin n} (hl : Law p) (hi0 : 0 < p i)
    (ha : 1 < α) (hij : i ≠ j) (he : p i = p j) (hk0 : 0 < p k) (hk : p k < p i) :
    ∃ u w : ℝ → Fin n → ℝ, u 0 = p ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = entropy α p ∧
        positiveSupport (u t) = positiveSupport p ∧
        (∀ l, HasDerivAt (fun z => u z l) (w t l) t) ∧
        w t j = -1 ∧ (∀ l, l ≠ i → l ≠ j → l ≠ k → w t l = 0)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), u t j < u t i ∧ u t k < u t i) := by
  have hik : i ≠ k := fun h => hk.ne.symm (congrArg p h)
  have hjk : j ≠ k := fun h => hk.ne.symm (he.trans (congrArg p h))
  let d : Fin n → ℝ := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have hd : ∑ l, d l = 0 := by simp [d,Finset.sum_sub_distrib]
  have he' : ∑ l, (p l)^(α-1)*d l = 0 := by
    simp [d,mul_sub,mul_ite,Finset.sum_sub_distrib,he]
  have hz : ∀ l, p l = 0 → d l = 0 := by
    intro l h
    have hli : l ≠ i := fun e => hi0.ne' ((congrArg p e).symm.trans h)
    have hlj : l ≠ j := fun e => hi0.ne' (he.trans ((congrArg p e).symm.trans h))
    simp [d,hli,hlj]
  let f := fun t : ℝ => (∑ l, (p l)^α) -
    ∑ l ∈ (Finset.univ.erase i).erase k, (p l+t*d l)^α
  obtain ⟨g,h0,hg,hgc,hg0⟩ := path_power hl hi0 hk0 hik ha he' hz
  obtain ⟨a,b,ha0,hb0,hA,hB,hs⟩ :=
    path_solve hi0 hk0 hk.ne.symm ha (show velocityNear f 0 from ⟨g,hg,hgc⟩) h0 (d i+d k)
  obtain ⟨hu,hu',hf⟩ := path_mass hl hi0 hk0 hik ha hd hz ha0 hb0 hA.cont hB.cont hs
  obtain ⟨A,hA,_⟩ := hA
  obtain ⟨B,hB,_⟩ := hB
  have hgf : HasDerivAt f (g 0) 0 := hg.self_of_nhds
  rw [hg0] at hgf
  obtain ⟨hAt,_⟩ := pair_velocity hi0 hk0 hk.ne.symm ha ha0 hb0
    hA.self_of_nhds hB.self_of_nhds hgf hs
  let u := fun t l => if l = i then a t else if l = k then b t else p l+t*d l
  let w := fun t l => if l = i then A t else if l = k then B t else d l
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l, HasDerivAt (fun z => u z l) (w t l) t := by
    filter_upwards [hA,hB] with t ht ht' l
    by_cases h : l = i
    · simpa only [u,w,if_pos h] using ht
    by_cases h' : l = k
    · simpa only [u,w,if_neg h,if_pos h'] using ht'
    simpa only [u,w,if_neg h,if_neg h',one_mul] using
      ((hasDerivAt_id' t).mul_const (d l)).const_add (p l)
  refine ⟨u,w,hu,hu',?_,?_⟩
  · filter_upwards [hf,hv] with t ht ht'
    exact ⟨ht.1,ht.2.1,ht.2.2,ht',by simp [w,d,hij.symm,hjk],
      fun l hi hj hk' => by simp [w,d,hi,hj,hk']⟩
  have hc (l : Fin n) : ContinuousAt (fun t => u t l) 0 :=
    (hv.self_of_nhds l).continuousAt
  have hlk : ∀ᶠ t in 𝓝 (0:ℝ), u t k < u t i := by
    exact (hc k).eventually_lt (hc i) (by change u 0 k < u 0 i; rw [show u 0 = p from hu]; exact hk)
  have hder := (hv.self_of_nhds i).sub (hv.self_of_nhds j)
  have hslope : 0 < w 0 i - w 0 j := by simp [w,hAt,d,hij,hij.symm,hjk]
  have hpos := ((hasDerivAt_iff_tendsto_slope.mp hder).mono_left (nhdsGT_le_nhdsNE 0)).eventually (Ioi_mem_nhds hslope)
  filter_upwards [hpos,hlk.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt ht0
  rw [slope_def_field] at ht
  change (u t i-u t j-(u 0 i-u 0 j))/(t-0) ∈ Ioi (0:ℝ) at ht
  rw [show u 0 = p from hu,he,sub_self,sub_zero,sub_zero] at ht
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right (show 0 < t from ht0)).mp ht),hlt⟩

end Selection
