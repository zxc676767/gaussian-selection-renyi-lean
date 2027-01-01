import Run18Peak

/-! An entropy-uniform formula for the solution family, its cardinality
and both least stopping depths. -/
noncomputable section
open Real Set
namespace Selection

def Peak18Exact (n : ℕ) [NeZero n] (a h : ℝ) :=
  (1:ℝ)/n < full18Head 1 (n-1) a h ∧ full18Head 1 (n-1) a h < 1 ∧
  {p : Fin n → ℝ | Orbit11Opt true a h p} = range (full18Law n a h) ∧
  {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = n ∧
  run18First n a h = 1 ∧ run18Stable n a h = 1

variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem peak18_exact (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : Peak18Range n a) : Peak18Exact n a h := by
  have hn : 1 < n := by
    have hn' := lt_trans hh.1 hh.2
    have hm : (1:ℝ) < n := (log_pos_iff (Nat.cast_nonneg n)).mp hn'
    exact_mod_cast hm
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  obtain ⟨hl,hu,i,hi⟩ := full18_model ha hq.1 hq.2.1 (peak18_pattern ha hh hr q hq) hn
  have hs : {p : Fin n → ℝ | Orbit11Opt true a h p} = range (full18Law n a h) := by
    ext p
    constructor
    · intro hp
      have ht := peak18_pattern ha hh hr p hp
      obtain ⟨j,hj⟩ := (full18_model ha hp.1 hp.2.1 ht hn).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap n a h i j,←hi]
    exact tail18_permute hq _
  refine ⟨hl,hu,hs,?_,run18_only_binary ha hh (peak18_binary ha hh hr)⟩
  rw [hs,←image_univ,ncard_image_of_injective _ (full18_injective hn hl),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

theorem peak18_iff (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : Peak18Range n a) (p : Fin n → ℝ) :
    Orbit11Opt true a h p ↔ Law p ∧ entropy a p = h ∧ TwoPattern p 1 (n-1) := by
  refine ⟨fun hp => ⟨hp.1,hp.2.1,peak18_pattern ha hh hr p hp⟩,?_⟩
  rintro ⟨hp,he,ht⟩
  have hn : 1 < n := by
    have hm : (1:ℝ) < n := (log_pos_iff (Nat.cast_nonneg n)).mp (hh.1.trans hh.2)
    exact_mod_cast hm
  obtain ⟨i,hi⟩ := (full18_model ha hp he ht hn).2.2
  change p ∈ {p : Fin n → ℝ | Orbit11Opt true a h p}
  rw [(peak18_exact ha hh hr).2.2.1]
  exact ⟨i,hi.symm⟩

end Selection

