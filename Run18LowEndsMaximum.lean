import Run18LowEndsMax

/-! The entire maximizing set, with the two least stopping depths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q : Fin n → ℝ} {a h x y : ℝ}

variable [NeZero n]

theorem lowends18_maximum (hn : 3 ≤ n) (ha : 1 < a) (hh' : h ∈ Ioo 0 (log 2))
    (hg : BandTest18Large n a h) : Peak18Exact n a h := by
  have hh := lowends18_entropy hn hh'
  have hshape (p : Fin n → ℝ) (ho : Orbit11Opt true a h p) :=
    (lowends18_max hn ha hh' ho).1 hg
  have hcard (p : Fin n → ℝ) (ho : Orbit11Opt true a h p) :
      (positiveMasses p).card ≤ 2 := by
    obtain ⟨_,_,hpm⟩ := hshape p ho
    exact hpm.small
  have hn : 1 < n := by omega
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
