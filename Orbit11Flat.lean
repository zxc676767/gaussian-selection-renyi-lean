import Orbit11Local
import Orbit11Win

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory
variable {n k : ℕ} {α h : ℝ} {p : Fin n → ℝ}

def orbit11Uniform (n k : ℕ) :=
  rankedMass n k 0 (k:ℝ)⁻¹ ((k:ℝ)⁻¹/2)

def orbit11UniformWidth (k : ℕ) :=
  k * (∫ t, gaussianPhi t ^ k * gaussianOmega t * t)

theorem orbit11_uniform_iff (ha : 1 < α) (hk : 0 < k) :
    (p ∈ twoList n α h ∧ TwoPattern p k 0) ↔
      k ≤ n ∧ h = log k ∧ p = orbit11Uniform n k := by
  constructor
  · rintro ⟨ht,x,y,hxy⟩
    have hn : k ≤ n := by
      have hu := (massClass p x).card_le_univ
      simpa [hxy.2.2.1] using hu
    refine ⟨hn,ht.2.1.symm.trans (hxy.emptyEntropy ht.1 ha),?_⟩
    rw [hxy.replaceEmpty.ranked ht.2.2.2,hxy.emptyValue ht.1]
    rfl
  rintro ⟨hn,rfl,rfl⟩
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hv := inv_pos.mpr hK
  have hx : 0 < (k:ℝ)⁻¹/2 := by linarith
  have hy : (k:ℝ)⁻¹/2 < (k:ℝ)⁻¹ := by linarith
  have ht := rankedMass_two (n := n) (k := k) (l := 0) hn hx hy
  have hp := ht.total.mpr (by simp [hK.ne'])
  exact ⟨⟨hp,ht.emptyEntropy hp ha,ht.small,rankedMass_antitone _ _ _ hx hy⟩,_,_,ht⟩

theorem orbit11_uniform_width [NeZero n] (ha : 1 < α)
    (ht : p ∈ twoList n α h) (hk : 0 < k) (hu : TwoPattern p k 0) :
    gaussianWidth p = orbit11UniformWidth k := by
  have hq : p ∈ orbit11List false n α h := Or.inl ⟨ht,k,hk,hu⟩
  obtain ⟨v,hs⟩ := full10_face_solution ha ht.1 ht.2.1 (orbit11_list_stationary ha hq)
  obtain ⟨he,hc⟩ := orbit11_flat_log ha ht.1 ht.2.1 hu
  have he' : entropy α p = log (positiveSupport p).card := by rw [ht.2.1,hc,he]
  have hu' := (entropy_eq_log_support_iff ht.1 ha).mp he'
  obtain ⟨j,hj,hj'⟩ := hs.top
  obtain ⟨T,η,_,hT⟩ := hs.price
  have hv (i : Fin n) (hi : i ∈ positiveSupport p) : v i = 0 := by
    rw [(hT i (mem_positiveSupport.mp hi)).2,hu' i hi,← hu' j (mem_positiveSupport.mpr hj),
      ← (hT j hj).2,hj']
  have hK (t : ℝ) : gaussianK p v t = gaussianPhi t ^ k := by
    unfold gaussianK
    have hf : (∏ j ∈ positiveSupport p, gaussianPhi (t-v j)) =
        ∏ _ ∈ positiveSupport p, gaussianPhi t :=
      Finset.prod_congr rfl fun i hi => by rw [hv i hi,sub_zero]
    rw [hf,Finset.prod_const,hc]
  rw [← hs.value,orbit11_trial_sum ht.1,orbit11UniformWidth]
  simp only [hK]
  calc
    _ = ∑ _ ∈ positiveSupport p, (∫ t, gaussianPhi t ^ k * gaussianOmega t * t) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [hv i hi,sub_zero]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hc]

end Selection
