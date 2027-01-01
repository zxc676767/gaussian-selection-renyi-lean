import Orbit12Mix

/-! Inversion at fixed Gaussian width. Both directions preserve the
entire optimizing set. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α w : ℝ} {p q : Fin n → ℝ}

theorem orbit12_saturation (ha : 1 < α) (hp : Law p)
    (hw : 0 ≤ w) (he : w ≤ gaussianWidth p)
    (hm : IsMinOn (entropy α) {r | Law r ∧ w ≤ gaussianWidth r} p) :
    gaussianWidth p = w := by
  rcases he.eq_or_lt with he'|he'
  · exact he'.symm
  have h0 : 0 < entropy α p := by
    apply lt_of_le_of_ne (entropy_nonneg hp ha)
    intro e
    exact (hw.trans_lt he').ne' (orbit12_vertex hp ((entropy_eq_zero_iff hp ha).mp e.symm))
  have hu : {q : Fin n → ℝ | Law q → w < gaussianWidth q} ∈ 𝓝 p :=
    eventually_nhdsWithin_iff.mp (((gaussianWidth_continuous n) p hp).eventually
      (lt_mem_nhds he'))
  obtain ⟨q,r,hq,hr,hq',hr',_,_,hne,eq⟩ :=
    entropy_slack_midpoint ha le_rfl hp h0 hu
  have h1 := (orbit12_power ha hp hq').mp (isMinOn_iff.mp hm q ⟨hq',(hq hq').le⟩)
  have h2 := (orbit12_power ha hp hr').mp (isMinOn_iff.mp hm r ⟨hr',(hr hr').le⟩)
  have hc := (orbit12_strict_power n ha).2 hq' hr' hne (half_pos zero_lt_one)
    (half_pos zero_lt_one) (by norm_num)
  rw [eq,smul_eq_mul,smul_eq_mul] at hc
  linarith only [hc,h1,h2]

theorem orbit12_lower_iff (ha : 1 < α) (hp : Law p) :
    IsMinOn gaussianWidth {r | Law r ∧ entropy α r = entropy α p} p ↔
    IsMaxOn (entropy α) {r | Law r ∧ gaussianWidth r = gaussianWidth p} p := by
  constructor
  · intro hm
    refine isMaxOn_iff.mpr ?_
    rintro q ⟨hq,he⟩
    exact le_of_not_gt fun hh => (gaussian_min_strict ha hp hq hh hm).ne he.symm
  intro hm
  refine isMinOn_iff.mpr ?_
  rintro q ⟨hq,he⟩
  apply le_of_not_gt
  intro hlt
  obtain ⟨r,hr,hw,hhr⟩ := orbit12_improve_up ha hq hp hlt
  exact hhr.not_le ((isMaxOn_iff.mp hm r ⟨hr,hw⟩).trans_eq he.symm)

theorem orbit12_upper_iff (ha : 1 < α) (hp : Law p) :
    IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = entropy α p} p ↔
    IsMinOn (entropy α) {r | Law r ∧ gaussianWidth r = gaussianWidth p} p := by
  constructor
  · intro hm
    refine isMinOn_iff.mpr ?_
    rintro q ⟨hq,he⟩
    exact le_of_not_gt fun hh => (gaussian_max_strict ha hq hp hh hm).ne he
  intro hm
  have hs : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  have ht : IsCompact {q : Fin n → ℝ | Law q ∧ gaussianWidth p ≤ gaussianWidth q} :=
    hs.of_isClosed_subset
      (hs.isClosed.isClosed_le (continuousOn_const (c := gaussianWidth p))
        (gaussianWidth_continuous n)) (fun _ h => h.1)
  obtain ⟨r,⟨hr,hw⟩,hmin⟩ := ht.exists_isMinOn ⟨p,hp,le_rfl⟩
    ((entropy_continuousOn n ha).mono (fun _ h => h.1))
  have he := orbit12_saturation ha hr (orbit12_nonneg hp) hw hmin
  have hle := isMinOn_iff.mp hm r ⟨hr,he⟩
  refine isMaxOn_iff.mpr ?_
  rintro q ⟨hq,hq'⟩
  apply le_of_not_gt
  intro hlt
  exact hlt.ne' (orbit12_saturation ha hq (orbit12_nonneg hp) hlt.le
    (isMinOn_iff.mpr fun t ht' => hq'.trans_le (hle.trans (isMinOn_iff.mp hmin t ht'))))

end Selection
