import Run18LowEndsBijection
import Run18LowEndsRoot
import Run18LowEndsMax

/-! The full minimizing set is a single orbit of size n(n-1). -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q : Fin n → ℝ} {a h x y : ℝ}

variable [NeZero n]

def LowEnds18Minimum (n : ℕ) [NeZero n] (a h : ℝ) : Prop :=
  (∃ x y, 0 < y ∧ y < x ∧ {p : Fin n → ℝ | Orbit11Opt false a h p} =
    range (lowends18Law (n := n) x y)) ∧
  {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n*(n-1) ∧
  ∀ p : Fin n → ℝ, Orbit11Opt false a h p ↔ Law p ∧ entropy a p = h ∧ TwoPattern p 1 1

theorem lowends18_minimum (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hg : BandTest18Large n a h) : LowEnds18Minimum n a h := by
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) false ha
    (Ioo_subset_Icc_self (lowends18_entropy hn hh))
  obtain ⟨x,y,ht⟩ := lowends18_min hn ha hh hg hq
  have hperm (p : Fin n → ℝ) (hu : TwoMass p 1 1 x y) : Orbit11Opt false a h p := by
    obtain ⟨σ,rfl⟩ := ht.permutation hu
    exact full18_permute hq σ
  have hs : {p : Fin n → ℝ | Orbit11Opt false a h p} =
      range (lowends18Law (n := n) x y) := by
    ext p
    constructor
    · intro hp
      exact lowends18_labels (lowends18_root ha hq.1 hq.2.1 ht hp.1 hp.2.1
        (lowends18_min hn ha hh hg hp))
    rintro ⟨s,rfl⟩
    exact hperm _ (lowends18_model ht.1 ht.2.1 s)
  refine ⟨⟨x,y,ht.1,ht.2.1,hs⟩,?_,?_⟩
  · rw [hs,←image_univ,ncard_image_of_injective _ (lowends18_injective ht.1 ht.2.1),
      ncard_univ,Nat.card_eq_fintype_card,lowends18_card]
  intro p
  exact ⟨fun hp => ⟨hp.1,hp.2.1,lowends18_min hn ha hh hg hp⟩,fun hp =>
    hperm p (lowends18_root ha hq.1 hq.2.1 ht hp.1 hp.2.1 hp.2.2)⟩

end Selection
