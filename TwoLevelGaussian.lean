import GaussianExtrema
import TwoLevelFinite

/-! Finite comparison for Gaussian selection on the entire two-level locus.
The last two results identify the exact extra hypothesis needed to apply
the comparison to the unrestricted entropy level. -/
noncomputable section
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

/-- All placements of an admissible pair of mass blocks have the same
best reward, even if zeros are present. -/
theorem gaussian_two_pattern_constant {k l : ℕ} {q : Fin n → ℝ}
    (hk : 0 < k) (hl : 0 < l) (hα : 1 < α)
    (hp : Law p) (ht : TwoPattern p k l) (hq : Law q) (hu : TwoPattern q k l)
    (he : entropy α p = entropy α q) : gaussianWidth p = gaussianWidth q := by
  obtain ⟨x,y,hxy⟩ := ht
  obtain ⟨u,v,huv⟩ := hu
  obtain ⟨a,ha,hx,hy⟩ := hxy.root hk hl hα hp he
  obtain ⟨hu,hv⟩ := ha.identify hk hl hα huv hq rfl
  rw [hx,hy] at hxy
  rw [hu,hv] at huv
  obtain ⟨σ,hσ⟩ := huv.permutation hxy
  exact (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)

theorem gaussian_two_list_extrema (n : ℕ) [NeZero n] (hα : 1 < α)
    (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃ p ∈ twoList n α h, ∃ q ∈ twoList n α h,
      ∀ r : Fin n → ℝ, Law r → entropy α r = h → (positiveMasses r).card ≤ 2 →
        gaussianWidth p ≤ gaussianWidth r ∧ gaussianWidth r ≤ gaussianWidth q := by
  have hc := (twoList_finite n hα h).isCompact
  have hn := twoList_nonempty (NeZero.pos n) hα hh
  have hF : ContinuousOn gaussianWidth (twoList n α h) :=
    (gaussianWidth_continuous n).mono fun _ hp => hp.1
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn hF
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hn hF
  refine ⟨p,hp,q,hq,?_⟩
  intro r hr he ht
  obtain ⟨s,hs,σ,rfl⟩ := twoList_orbit hα hr he ht
  rw [gaussianWidth_perm]
  exact ⟨hmin hs,hmax hs⟩

theorem gaussian_two_list_min_iff (hα : 1 < α) :
    IsMinOn gaussianWidth (twoList n α h) p ↔
    IsMinOn gaussianWidth {r : Fin n → ℝ | Law r ∧ entropy α r = h ∧
      (positiveMasses r).card ≤ 2} p := by
  constructor
  · intro hm
    apply isMinOn_iff.mpr
    rintro r ⟨hr,he,ht⟩
    obtain ⟨s,hs,σ,rfl⟩ := twoList_orbit hα hr he ht
    rw [gaussianWidth_perm]
    exact hm hs
  exact fun hm => hm.on_subset fun _ hr => ⟨hr.1,hr.2.1,hr.2.2.1⟩

theorem gaussian_two_list_max_iff (hα : 1 < α) :
    IsMaxOn gaussianWidth (twoList n α h) p ↔
    IsMaxOn gaussianWidth {r : Fin n → ℝ | Law r ∧ entropy α r = h ∧
      (positiveMasses r).card ≤ 2} p := by
  constructor
  · intro hm
    apply isMaxOn_iff.mpr
    rintro r ⟨hr,he,ht⟩
    obtain ⟨s,hs,σ,rfl⟩ := twoList_orbit hα hr he ht
    rw [gaussianWidth_perm]
    exact hm hs
  exact fun hm => hm.on_subset fun _ hr => ⟨hr.1,hr.2.1,hr.2.2.1⟩

/-- Only existence of one minimizing law with at most two levels is
needed for equality of the minimum values. -/
theorem gaussian_two_list_global_min (hα : 1 < α)
    (hshape : ∃ q : Fin n → ℝ, Law q ∧ entropy α q = h ∧ (positiveMasses q).card ≤ 2 ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) :
    IsMinOn gaussianWidth (twoList n α h) p ↔
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p := by
  constructor
  · intro hm
    obtain ⟨q,hq,he,ht,hmin⟩ := hshape
    have hl := isMinOn_iff.mp ((gaussian_two_list_min_iff hα).mp hm) q ⟨hq,he,ht⟩
    exact isMinOn_iff.mpr fun r hr => hl.trans (isMinOn_iff.mp hmin r hr)
  exact fun hm => hm.on_subset fun _ hr => ⟨hr.1,hr.2.1⟩

theorem gaussian_two_list_global_max (hα : 1 < α)
    (hshape : ∃ q : Fin n → ℝ, Law q ∧ entropy α q = h ∧ (positiveMasses q).card ≤ 2 ∧
      IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q) :
    IsMaxOn gaussianWidth (twoList n α h) p ↔
      IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p := by
  constructor
  · intro hm
    obtain ⟨q,hq,he,ht,hmax⟩ := hshape
    have hl := isMaxOn_iff.mp ((gaussian_two_list_max_iff hα).mp hm) q ⟨hq,he,ht⟩
    exact isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hmax r hr).trans hl
  exact fun hm => hm.on_subset fun _ hr => ⟨hr.1,hr.2.1⟩

end Selection
