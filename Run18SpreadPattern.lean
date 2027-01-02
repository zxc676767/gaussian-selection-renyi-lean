import Run18RegimeMax
import List12Endpoint

/-! The two-level conclusion on any face in the low order range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem BandTest18Pair.spread18_pattern (H : BandTest18Pair p a h i j) (hp : Law p)
    (hc : (positiveMasses p).card ≤ 2) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n-1 ∧ TwoPattern p 1 m := by
  have hs : ({p i,p j} : Finset ℝ) ⊆ positiveMasses p := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_positiveMasses.mpr ⟨i,H.pos.trans H.lt,rfl⟩
    exact mem_positiveMasses.mpr ⟨j,H.pos,rfl⟩
  have he := Finset.eq_of_subset_of_card_le hs (hc.trans (by simp [H.lt.ne']))
  have ht : TwoPattern p 1 (massClass p (p j)).card := by
    refine ⟨p i,p j,H.pos,H.lt,orbit11_class_one ⟨i,rfl,fun _ => H.unique⟩,rfl,?_⟩
    intro k
    rcases (hp.1 k).eq_or_lt with hz|hz
    · exact Or.inr (Or.inr hz.symm)
    have hk : p k ∈ positiveMasses p := mem_positiveMasses.mpr ⟨k,hz,rfl⟩
    rw [← he] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    exact hk.imp_right Or.inl
  refine ⟨_,Finset.card_pos.mpr ⟨j,mem_massClass.mpr rfl⟩,?_,ht⟩
  have hl : (positiveSupport p).card ≤ n := by
    simpa using Finset.card_le_univ (positiveSupport p)
  rw [ht.support_card] at hl
  omega

theorem spread18_two [NeZero n] (ha : 1 < a) (hb : a-1 ≤ 1/37)
    (ho : Orbit11Opt false a h p) :
    (positiveMasses p).card ≤ 2 := by
  have hm : IsMinOn gaussianWidth {q | Law q ∧ entropy a q = h} p := ho.2.2
  apply list12_levels ha ho.1 ho.2.1 _ (Or.inr (Or.inl hb))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
