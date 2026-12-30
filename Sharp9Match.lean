import Sharp9Moment
import Sharp9Ratio

/-! The matching displacement lies between the mean and the largest
offset. All comparisons are for arbitrary finite support. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp9_omega_lt (h : x ≠ y) :
    gaussianOmega x + deriv gaussianOmega x * (y-x) < gaussianOmega y := by
  have hs : StrictMono (deriv gaussianOmega) := strictMono_of_deriv_pos gaussianOmega_second_pos
  let D := deriv gaussianOmega
  have hd (z) := (gaussianOmega_deriv z).differentiableAt.hasDerivAt
  rcases lt_or_gt_of_ne h with he|he
  · obtain ⟨t,ht,hder⟩ := exists_hasDerivAt_eq_slope gaussianOmega D he
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hh := (lt_div_iff₀ (sub_pos.mpr he)).mp ((hs ht.1).trans_eq hder)
    linarith only [hh]
  obtain ⟨t,ht,hder⟩ := exists_hasDerivAt_eq_slope gaussianOmega D he
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hh := (div_lt_iff₀ (sub_pos.mpr he)).mp (hder.symm.trans_lt (hs ht.2))
  linarith only [hh]

theorem sharp9_sum (hk : 0 < k) (t : ℝ) :
    gaussianReverseSum (nearUniform k) 0 t = (k:ℝ)*gaussianOmega t := by
  have hs : positiveSupport (nearUniform k) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (nearUniform_pos hk i))
  simp only [gaussianReverseSum,hs,Pi.zero_apply,sub_zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem sharp9_mean (hk : 0 < k) (hr : k = (positiveSupport p).card)
    (hz : (∑ i ∈ positiveSupport p, v i) = (k:ℝ)*z)
    (ht : ∃ i, 0 < p i ∧ z < v i) (x t : ℝ) :
    gaussianReverseSum (nearUniform k) 0 (t-(x+z)) < gaussianReverseSum p v (t-x) := by
  rw [sharp9_sum hk,gaussianReverseSum]
  let u := t-(x+z)
  have he : (k:ℝ)*gaussianOmega u =
      ∑ i ∈ positiveSupport p, (gaussianOmega u + deriv gaussianOmega u * (z-v i)) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.sum_const,hz,← hr,nsmul_eq_mul,nsmul_eq_mul]
    ring
  change (k:ℝ)*gaussianOmega u < _
  rw [he]
  apply Finset.sum_lt_sum
  · intro i _
    rw [show z-v i = t-x-v i-u by unfold u; ring]
    exact long_omega_tangent _ _
  obtain ⟨i,hi,hl⟩ := ht
  refine ⟨i,mem_positiveSupport.mpr hi,?_⟩
  rw [show z-v i = t-x-v i-u by unfold u; ring]
  exact sharp9_omega_lt (by unfold u; linarith only [hl])

theorem sharp9_max (hk : 0 < k) (hr : k = (positiveSupport p).card)
    {a : ℝ} (hu : ∀ i, 0 < p i → v i ≤ a) (ht : ∃ i, 0 < p i ∧ v i < a) (x t : ℝ) :
    gaussianReverseSum p v (t-x) < gaussianReverseSum (nearUniform k) 0 (t-(x+a)) := by
  rw [sharp9_sum hk,hr,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_lt_sum
  · intro i hi
    exact gaussianOmega_strictAnti.antitone (by linarith only [hu i (mem_positiveSupport.mp hi)])
  obtain ⟨i,hi,hl⟩ := ht
  exact ⟨i,mem_positiveSupport.mpr hi,gaussianOmega_strictAnti (by linarith only [hl])⟩

theorem sharp9_match (hp : Law p) (hk : 0 < k) (hr : k = (positiveSupport p).card)
    {a : ℝ} (hz : (∑ i ∈ positiveSupport p, v i) = (k:ℝ)*z)
    (hu : ∀ i, 0 < p i → v i ≤ a)
    (ht : ∃ i, 0 < p i ∧ z < v i) (hl : ∃ i, 0 < p i ∧ v i < a) (x : ℝ) :
    ∃ y ∈ Ioo (x+z) (x+a), gaussianM (nearUniform k) 0 y = gaussianM p v x ∧
      deriv (gaussianM p v) x ≤ deriv (gaussianM (nearUniform k) 0) y := by
  have hb := nearUniform_law hk
  have h1 := sharp9_order hb hp (sharp9_mean hk hr hz ht x)
  have h2 := sharp9_order hp hb (sharp9_max hk hr hu hl x)
  obtain ⟨i,hi,hzi⟩ := ht
  have ha := add_lt_add_left (hzi.trans_le (hu i hi)) x
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc ha.le
    (gaussianM_continuous hb 0).continuousOn (show gaussianM p v x ∈ Icc _ _ from ⟨h1.le,h2.le⟩)
  have hm := gaussianM_increasing hb 0
  exact ⟨y,⟨hm.lt_iff_lt.mp (h1.trans_eq he.symm),hm.lt_iff_lt.mp (he.trans_lt h2)⟩,he,
    sharp9_fixed_score hp hk hr he⟩

end Selection
