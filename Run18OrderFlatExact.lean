import Run18LowEndsMaximum

/-! An equal-tail shape for every maximizer gives the full solution set, its cardinality and both least stopping layers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordflat18_exact [NeZero n] (hn : 3 ≤ n) (ha : 1 < a) (hh' : h ∈ Ioo 0 (log 2))
    (hshape : ∀ p : Fin n → ℝ, Orbit11Opt true a h p → TwoPattern p 1 (n-1)) :
    Peak18Exact n a h := by
  have hh := lowends18_entropy hn hh'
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
