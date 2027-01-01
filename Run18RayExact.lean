import Run18RayOrder

/-! Above the actual threshold the one-leader formula gives
all maximizers, the exact count and both least stopping layers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem ray18_exact (ht : ray18Tau n < a) (hh : h ∈ Ioo 0 (log n)) : Peak18Exact n a h := by
  obtain ⟨b,hb,hba⟩ := ray18_earlier ht
  have ha := hb.1.trans hba
  have hshape (p : Fin n → ℝ) (ho : Orbit11Opt true a h p) :=
    hb.2.force hb.1 hba hh ho
  have hcard (p : Fin n → ℝ) (ho : Orbit11Opt true a h p) :
      (positiveMasses p).card ≤ 2 := by
    obtain ⟨_,_,hpm⟩ := hshape p ho
    exact hpm.small
  have hn : 1 < n := by
    have hn' := lt_trans hh.1 hh.2
    have hm : (1:ℝ) < n := (log_pos_iff (Nat.cast_nonneg n)).mp hn'
    exact_mod_cast hm
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  obtain ⟨hl,hu,i,hi⟩ := full18_model ha hq.1 hq.2.1 (hshape q hq) hn
  have hs : {p : Fin n → ℝ | Orbit11Opt true a h p} = range (full18Law n a h) := by
    ext p
    constructor
    · intro hp
      have ht := hshape p hp
      obtain ⟨j,hj⟩ := (full18_model ha hp.1 hp.2.1 ht hn).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap n a h i j,←hi]
    exact tail18_permute hq _
  refine ⟨hl,hu,hs,?_,run18_only_binary ha hh hcard⟩
  rw [hs,←image_univ,ncard_image_of_injective _ (full18_injective hn hl),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection
