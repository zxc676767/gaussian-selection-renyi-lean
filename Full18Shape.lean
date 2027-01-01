import Full18Window
import Full18Interior

/-! A single near-one order interval for the one-large minimizing orbit
over the entire entropy range bounded away from zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {a h ε : ℝ}

theorem full18_scale (K : ℝ) :
    ∀ᶠ a in 𝓝[>] (1:ℝ), (a-1)*K ≤ 1/10 := by
  have hc : Continuous (fun a : ℝ => (a-1)*K) := by fun_prop
  have he := hc.continuousAt.eventually
    (gt_mem_nhds (show ((1:ℝ)-1)*K < 1/10 by norm_num))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => le_of_lt h

theorem full18_pattern (n : ℕ) [NeZero n] (hε : 0 < ε) :
    ∃ b > (1:ℝ), ∀ a ∈ Ioo 1 b, ∀ h ∈ Ico ε (log n), ∀ p : Fin n → ℝ,
      Orbit11Opt false a h p → TwoPattern p 1 (n-1) := by
  obtain ⟨D,hD⟩ := full18_atoms n hε
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hD.and (full18_scale (2+(8/3)*log (2*(n:ℝ))+2*D)))
  refine ⟨b,hb,?_⟩
  intro a ha h hh p ho
  have hw : Full18Window p a D := ⟨ha.1,(he ha).2,(he ha).1 h hh.1 p ho⟩
  have hm := hw.min_shape ho.1 ho.2.1 ho.2.2
  obtain ⟨k,l,_,_,hn,hk,ht⟩ := near_orbit_pattern true ha.1 ho.1 hw.full hm.1
    (ho.2.1.trans_lt hh.2).ne hm.2
  change k = 1 at hk
  rwa [hk,show l = n-1 by omega] at ht

theorem full18_permute (ho : Orbit11Opt false a h q) (σ : Equiv.Perm (Fin n)) :
    Orbit11Opt false a h (q ∘ σ) := by
  refine ⟨law_comp_perm ho.1 σ,(entropy_permute _ _ _).trans ho.2.1,?_⟩
  apply isMinOn_iff.mpr
  intro x hx
  exact (gaussianWidth_perm q σ).trans_le
    (isMinOn_iff.mp (show IsMinOn gaussianWidth {r | Law r ∧ entropy a r = h} q from ho.2.2) x hx)

omit [NeZero n] in
theorem full18_orbit (ha : 1 < a) (hp : Law p) (he : entropy a p = h)
    (ht : TwoPattern p 1 (n-1)) (hq : Law q) (he' : entropy a q = h)
    (ht' : TwoPattern q 1 (n-1)) : ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨x,hx,hx',σ,hσ⟩ := orbit_pattern ha hp he ht
  obtain ⟨y,hy,hy',τ,hτ⟩ := orbit_pattern ha hq he' ht'
  have hxy := pattern_sorted_unique (by decide : 0 < (1:ℕ)) ha
    hx.1 hx.2.1 hx' hx.2.2.2 hy.1 hy.2.1 hy' hy.2.2.2
  refine ⟨σ.trans τ.symm,?_⟩
  rw [hσ,hτ,hxy]
  ext i
  simp

theorem full18_iff (n : ℕ) [NeZero n] (hε : 0 < ε) :
    ∃ b > (1:ℝ), ∀ a ∈ Ioo 1 b, ∀ h ∈ Ico ε (log n), ∀ p : Fin n → ℝ,
      Orbit11Opt false a h p ↔ Law p ∧ entropy a p = h ∧ TwoPattern p 1 (n-1) := by
  obtain ⟨b,hb,h⟩ := full18_pattern n hε
  refine ⟨b,hb,?_⟩
  intro a ha u hu p
  constructor
  · exact fun hp => ⟨hp.1,hp.2.1,h a ha u hu p hp⟩
  rintro ⟨hp,he,ht⟩
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) false ha.1
    (show u ∈ Icc 0 (log n) from ⟨hε.le.trans hu.1,hu.2.le⟩)
  obtain ⟨σ,hσ⟩ := full18_orbit ha.1 hp he ht hq.1 hq.2.1 (h a ha u hu q hq)
  rw [hσ]
  exact full18_permute hq σ

end Selection
