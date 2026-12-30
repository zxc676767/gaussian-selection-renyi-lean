import Reg8Complete
import Reg8Pattern

/-! Exact finite classification for the low-order windows.
The reduced set tests the smallest-support entropy endpoint and
the one-large-mass branches. It preserves ties without a genericity
assumption. -/
noncomputable section
open Set Real
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ} {α h : ℝ}

theorem Reg8Range.near (hr : Reg8Range n α h) :
    NearExtremaRange α n := by
  left
  rcases hr with h1|⟨h1,_⟩
  · linarith only [h1]
  exact h1

variable [NeZero n]

theorem gaussian_reg8_min_candidate (ha : 1 < α) (hr : Reg8Range n α h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (TwoPattern p ⌈exp h⌉₊ 0 ∨ TwoPattern p (⌈exp h⌉₊-1) 1) ∨
    ∃ l : ℕ, 1 < l ∧ 1+l ≤ n ∧ TwoPattern p 1 l :=
  reg8_pattern ha hp he (gaussian_reg8_min_two ha hr hp he hm)
    (gaussian_near_min_dimension ha hp he hr.near hm)

theorem gaussian_reg8_min_reduced_iff (ha : 1 < α) (hr : Reg8Range n α h)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := reg8_list_orbit ha hu he (gaussian_reg8_min_two ha hr hu he hu')
      (gaussian_near_min_dimension ha hu he hr.near hu')
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_reg8_min_reduced_orbit_iff (ha : 1 < α) (hr : Reg8Range n α h)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := reg8_list_orbit ha hp he (gaussian_reg8_min_two ha hr hp he hm)
      (gaussian_near_min_dimension ha hp he hr.near hm)
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_reg8_min_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_reg8_min_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection

