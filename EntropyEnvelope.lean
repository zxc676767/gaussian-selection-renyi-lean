import RenyiLaw

/-! A symmetric strictly concave objective can be improved at every law
with slack in its Rényi entropy budget. The entropy sublevels themselves
do not need to be convex. -/

noncomputable section
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {α h : ℝ} {F : (Fin n → ℝ) → ℝ}

theorem law_comp_perm (hp : Law p) (σ : Equiv.Perm (Fin n)) : Law (p ∘ σ) := by
  exact ⟨fun i => hp.1 (σ i), (Equiv.sum_comp σ p).trans hp.2⟩

/-- Swaps preserve the objective, so uniqueness forces a constant law. -/
theorem simplex_max_uniform (hsc : StrictConcaveOn ℝ {p | Law p} F)
    (hsym : ∀ p : Fin n → ℝ, ∀ σ : Equiv.Perm (Fin n), F (p ∘ σ) = F p)
    (hp : Law p) (hm : IsMaxOn F {p | Law p} p) :
    ∀ i, p i = (n : ℝ)⁻¹ := by
  have he : ∀ σ : Equiv.Perm (Fin n), p = p ∘ σ := by
    intro σ
    apply hsc.eq_of_isMaxOn hm _ hp (law_comp_perm hp σ)
    rw [isMaxOn_iff]
    intro q hq
    rw [hsym]
    exact hm hq
  intro i
  have hc : ∀ j, p j = p i := by
    intro j
    simpa only [Function.comp_apply, Equiv.swap_apply_left] using congrFun (he (Equiv.swap j i)) j
  have hs : (n : ℝ) * p i = 1 := by
    calc
      _ = ∑ _j : Fin n, p i := by simp [nsmul_eq_mul]
      _ = ∑ j, p j := Finset.sum_congr rfl fun j _ => (hc j).symm
      _ = 1 := hp.2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le i.val).trans_lt i.isLt)
  exact (mul_left_cancel₀ hn.ne' (hs.trans (mul_inv_cancel₀ hn.ne').symm))

variable (hsc : StrictConcaveOn ℝ {p | Law p} F)
  (hsym : ∀ p : Fin n → ℝ, ∀ σ : Equiv.Perm (Fin n), F (p ∘ σ) = F p)
  (hF : ContinuousOn F {p | Law p})

include hsc hsym hF in
/-- Move toward the unrestricted optimizer and stop at any higher admissible
entropy. Only continuity of entropy along this segment is needed. -/
theorem entropy_improvement (ha : 1 < α) (hp : Law p)
    (hslack : entropy α p < h) (hh : h ≤ Real.log n) :
    ∃ q, Law q ∧ entropy α q = h ∧ F p < F q := by
  have hc : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨p, hp⟩ hF
  have hu1 : entropy α u = Real.log n :=
    (entropy_eq_log_iff hu ha).mpr (simplex_max_uniform hsc hsym hu hm)
  have hpu : F p < F u := by
    by_contra! hle
    have hm' : IsMaxOn F {p | Law p} p :=
      isMaxOn_iff.mpr fun _ hx => (hm hx).trans hle
    have he := hsc.eq_of_isMaxOn hm' hm hp hu
    exact (hslack.trans_le hh).ne (he.symm ▸ hu1)
  have sub : segment ℝ p u ⊆ {q | Law q} := hsc.1.segment_subset hp hu
  have hconn : IsPreconnected (segment ℝ p u) :=
    (convex_segment (𝕜 := ℝ) p u).isPreconnected
  have hmid := hconn.intermediate_value (left_mem_segment ℝ p u) (right_mem_segment ℝ p u)
    ((entropy_continuousOn n ha).mono sub)
  obtain ⟨q, hq, he⟩ := hmid (show h ∈ Set.Icc (entropy α p) (entropy α u) from
    ⟨hslack.le, hh.trans_eq hu1.symm⟩)
  refine ⟨q, sub hq, he, ?_⟩
  obtain ⟨a, b, ha0, hb0, hab, rfl⟩ := hq
  have hb : 0 < b := by
    apply lt_of_le_of_ne hb0
    intro h0
    have ha1 : a = 1 := by linarith
    rw [← h0, ha1, zero_smul, one_smul, add_zero] at he
    exact hslack.ne he
  calc
    F p = a * F p + b * F p := by rw [← add_mul, hab, one_mul]
    _ < a * F p + b * F u := add_lt_add_left (mul_lt_mul_of_pos_left hpu hb) _
    _ ≤ _ := hsc.concaveOn.2 hp hu ha0 hb0 hab

include hsc hsym hF in
/-- Every entropy-budget maximizer spends its entire admissible budget. -/
theorem entropy_cap_saturated (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n))
    (hp : Law p) (hle : entropy α p ≤ h)
    (hmax : IsMaxOn F {q | Law q ∧ entropy α q ≤ h} p) : entropy α p = h := by
  apply hle.eq_or_lt.resolve_right
  intro hslack
  obtain ⟨q, hq, he, hgt⟩ := entropy_improvement hsc hsym hF ha hp hslack hh.2
  exact (not_le_of_gt hgt) (isMaxOn_iff.mp hmax q ⟨hq, he.le⟩)

include hsc hsym hF in
/-- The exact-level and capped problems have exactly the same maximizers. -/
theorem entropy_cap_max_iff (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) (hp : Law p) :
    (entropy α p ≤ h ∧ IsMaxOn F {q | Law q ∧ entropy α q ≤ h} p) ↔
      (entropy α p = h ∧ IsMaxOn F {q | Law q ∧ entropy α q = h} p) := by
  constructor
  · rintro ⟨hle, hm⟩
    exact ⟨entropy_cap_saturated hsc hsym hF ha hh hp hle hm,
      hm.on_subset fun _ hx => ⟨hx.1, hx.2.le⟩⟩
  · rintro ⟨he, hm⟩
    refine ⟨he.le, isMaxOn_iff.mpr ?_⟩
    rintro q ⟨hq, hle⟩
    rcases hle.eq_or_lt with heq | hl
    · exact isMaxOn_iff.mp hm q ⟨hq, heq⟩
    obtain ⟨r, hr, he', hgt⟩ := entropy_improvement hsc hsym hF ha hq hl hh.2
    exact hgt.le.trans (isMaxOn_iff.mp hm r ⟨hr, he'⟩)

/-- Maximum objective value under an entropy budget, on its feasible domain. -/
def entropyEnvelope (F : (Fin n → ℝ) → ℝ) (α h : ℝ) : ℝ :=
  sSup (F '' {q | Law q ∧ entropy α q ≤ h})

include hsc hsym hF in
theorem entropy_envelope_attained (hn : 0 < n) (ha : 1 < α)
    (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃ p, Law p ∧ entropy α p = h ∧ entropyEnvelope F α h = F p ∧
      IsMaxOn F {q | Law q ∧ entropy α q ≤ h} p := by
  obtain ⟨_, p, _, _, hp, he, hbounds⟩ :=
    entropy_fiber_extrema hn ha hh (hF.mono fun _ hx => hx.1)
  have hm : IsMaxOn F {q | Law q ∧ entropy α q ≤ h} p :=
    ((entropy_cap_max_iff hsc hsym hF ha hh hp).mpr
      ⟨he, isMaxOn_iff.mpr fun q hq => (hbounds q hq.1 hq.2).2⟩).2
  refine ⟨p, hp, he, ?_, hm⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨p, ⟨hp, he.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hm hq

include hsc hsym hF in
theorem entropy_envelope_strictMonoOn (hn : 0 < n) (ha : 1 < α) :
    StrictMonoOn (entropyEnvelope F α) (Set.Icc 0 (Real.log n)) := by
  intro x hx y hy hxy
  obtain ⟨p, hp, he, hval, _⟩ := entropy_envelope_attained hsc hsym hF hn ha hx
  obtain ⟨q, _, _, hval', hm⟩ := entropy_envelope_attained hsc hsym hF hn ha hy
  obtain ⟨r, hr, her, hgt⟩ :=
    entropy_improvement hsc hsym hF ha hp (he.trans_lt hxy) hy.2
  rw [hval, hval']
  exact hgt.trans_le (isMaxOn_iff.mp hm r ⟨hr, her.le⟩)

end Selection
