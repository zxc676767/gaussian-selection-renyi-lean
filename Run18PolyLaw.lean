import Run18PolyCut
import Run18PeakLaw

/-! Dimension reduction for the maximum with the fifth-order secant bound. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem poly18_joint (ha : 1 < a) (htop : a ≤ 1.23) (hh : h ∈ Ioo 0 (log n))
    (hn : rankN (poly18Radius (a-1)) < n) : Peak18Exact n a h := by
  have hdim : 1 < n := by
    have hm : (1:ℝ) < n := (log_pos_iff (Nat.cast_nonneg n)).mp (hh.1.trans hh.2)
    exact_mod_cast hm
  have hu (p : Fin n → ℝ) (hp : Orbit11Opt true a h p) : rankUpper p :=
    of_not_not fun hq => hn.not_le (poly18_max_bound ha htop hh hp.1 hp.2.1 hp.2.2 hq)
  have hpat (p : Fin n → ℝ) (hp : Orbit11Opt true a h p) : TwoPattern p 1 (n-1) := by
    have hf := gaussian_max_full_support hp.1 ha hh.1 hp.2.1 hp.2.2
    obtain ⟨h2,ht⟩ := hu p hp
    obtain ⟨k,l,_,_,he,h1,hk⟩ :=
      near_orbit_pattern true ha hp.1 hf h2 (hp.2.1.trans_lt hh.2).ne ht
    have h1' : k = 1 := h1
    rwa [h1',show l = n-1 by omega] at hk
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  obtain ⟨hl,hr,i,hi⟩ := full18_model ha hq.1 hq.2.1 (hpat q hq) hdim
  have hs : {p : Fin n → ℝ | Orbit11Opt true a h p} = range (full18Law n a h) := by
    ext p
    constructor
    · intro hp
      have ht := hpat p hp
      obtain ⟨j,hj⟩ := (full18_model ha hp.1 hp.2.1 ht hdim).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap n a h i j,←hi]
    exact tail18_permute hq _
  refine ⟨hl,hr,hs,?_,run18_only_binary ha hh (fun p hp => (hu p hp).1)⟩
  rw [hs,←image_univ,ncard_image_of_injective _ (full18_injective hdim hl),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

theorem poly18_joint_test (ha : 1 < a) (htop : a ≤ 1.23)
    (hn : rankElementary (poly18Radius (a-1)) < n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have hb := sub_pos.mpr ha
  have hy : 0 ≤ poly18Radius (a-1) := by
    have hf := peak18_floor_pos
    unfold poly18Radius
    positivity
  have ht := (rank_index_bound hy le_rfl).trans_lt hn
  have hdim : rankN (poly18Radius (a-1)) < n := by exact_mod_cast ht
  exact fun _ hh => poly18_joint ha htop hh hdim

end Selection
