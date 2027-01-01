import Run18DaggerUpper
import Run18DaggerLabels
import Run18DaggerObstruction
import Paper17Faces
import Run18FloorExceptional

/-! A dimension-free score bound at the least positive mass.
Only a local minimum on the support face and two positive levels are needed. -/
noncomputable section
open Real SharpGap Finset Set
namespace Selection
variable {n : ℕ} [NeZero n] {h b : ℝ} {p v : Fin n → ℝ}

theorem PriceSolution.dagger18_score (hs : PriceSolution (1+b) h p v) (hb : 0 < b)
    (hr : (positiveMasses p).card ≤ 2) (he : ¬smallEnd p)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy (1+b) q = h ∧ positiveSupport q = positiveSupport p} p) :
    ∃ S : ℝ, 0 < S ∧ b*S^2 ≤ dagger18Z ∧
      ((positiveSupport p).card:ℝ) ≤ S*√(2*π)*exp (S^2/2) := by
  obtain ⟨i,j,k,hk,hkj,hji,hne,hmin⟩ := dagger18_labels hs.law hr he
  let S := gaussianM p v (-v j)
  have ha : 1 < 1+b := by linarith only [hb]
  have hj := hk.trans_eq hkj
  have hv := hs.ordered ha hj hji
  have hp : 0 < S := gaussianM_pos hs.law v _
  refine ⟨S,hp,dagger18_obstruction hb hp (sub_pos.mpr hv)
    (hs.floor18_necessary hb hk hkj hji hne hm) ?_,?_⟩
  · intro hl
    have hu := hs.dagger18_upper hb hk hkj hji hne hm
    exact (mul_le_mul_of_nonneg_left (hs.dagger18_rate (hj.trans hji) hv hl) hb.le).trans hu
  exact compact_label_bound (v := v) (a := v j) hs.law le_rfl (Finset.Subset.refl _)
    fun l hl => hs.rank_le ha hj (hmin l (mem_positiveSupport.mp hl))

theorem dagger18_score {a : ℝ} (ha : 1 < a) (hp : Orbit11Opt false a h p)
    (he : ¬smallEnd p) :
    ∃ S : ℝ, 0 < S ∧ (a-1)*S^2 ≤ dagger18Z ∧
      ((positiveSupport p).card:ℝ) ≤ S*√(2*π)*exp (S^2/2) := by
  have hh := sub_pos.mpr ha
  obtain ⟨v,hs⟩ := min_solution ha hp.1 hp.2.1 hp.2.2
  have hr := (theorem170 ha hp.1 hp.2.1).1 hp.2.2
  have ha' : a = 1+(a-1) := by ring
  have hs' : PriceSolution (1+(a-1)) h p v := by rw [←ha']; exact hs
  apply hs'.dagger18_score hh hr he
  rw [←ha']
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hp.2.2 q ⟨hq.1,hq.2.1⟩

end Selection
