import Cut18Step

/-! A sharp dimension-independent dichotomy for minimal admissible
support, distinct from the shape classification and from reversal tests. -/
noncomputable section
open Real Set
namespace Selection

def Cut18Minimal (α : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (h : ℝ) (p : Fin n → ℝ),
    Orbit11Opt false α h p → (positiveSupport p).card = ⌈exp h⌉₊

variable {n k : ℕ} [NeZero n] {α h c : ℝ} {p : Fin n → ℝ}

theorem cut18_width (ha : 1 < α) (ho : Orbit11Opt false α h p)
    (hk : 0 < k) (hn : k ≤ n) (hh : h ≤ log k) :
    gaussianWidth p ≤ orbit11UniformWidth k := by
  obtain ⟨hu,he,hw,_⟩ := orbit12_uniform ha hk hn
  rw [←hw]
  rcases hh.eq_or_lt with ht|ht
  · exact isMinOn_iff.mp (show IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p
      from ho.2.2) _ ⟨hu,he.trans ht.symm⟩
  exact (gaussian_min_strict ha ho.1 hu (ho.2.1.trans_lt (ht.trans_eq he.symm))
    (by rw [ho.2.1]; exact ho.2.2)).le

theorem cut18_above (ha : 1 < α) (hb : Cut18Bounds c) (hc : c < α) :
    Cut18Minimal α := by
  intro m inst u q ho
  have hh := entropy_support_lower_bound ho.1 ha
  rw [ho.2.1] at hh
  rcases (show 0 ≤ u from (entropy_nonneg ho.1 ha).trans_eq ho.2.1).eq_or_lt with h0|h0
  · rw [←h0,Real.exp_zero,Nat.ceil_one]
    exact (entropy_eq_zero_iff ho.1 ha).mp (ho.2.1.trans h0.symm)
  let j := ⌈exp u⌉₊
  have hj : 1 < j := Nat.lt_ceil.mpr (by simpa using (one_lt_exp_iff.mpr h0))
  have hp : 0 < j := Nat.zero_lt_of_lt hj
  have ht : u ≤ log j := (le_log_iff_exp_le (Nat.cast_pos.mpr hp)).mpr (Nat.le_ceil _)
  refine (hh.eq_or_lt.resolve_right ?_).symm
  intro hq
  have hm : j < m := hq.trans_le (by simpa using (positiveSupport q).card_le_univ)
  have hw : gaussianWidth q ∈ Icc 0 (orbit11UniformWidth j) :=
    ⟨orbit12_nonneg ho.1,cut18_width ha ho hp hm.le ht⟩
  have hw' : Orbit12Winner false α (gaussianWidth q) q :=
    (orbit12_dual ha).mpr ⟨rfl,by rw [ho.2.1];exact ho⟩
  exact hc.not_le (((orbit12_cut_big hp hm.le hw ha).mp ⟨q,hw',hq⟩).trans (hb m j hj hm _ hw))

theorem Cut18Tie.not_minimal {j : ℕ} (ht : Cut18Tie j α) (ha : 1 < α) :
    ¬ Cut18Minimal α := by
  rintro hmin
  obtain ⟨u,_,hbig,i,hi,hsmall⟩ := ht
  obtain ⟨p,hp,hp'⟩ := (list12_win_iff ha).mp hbig
  obtain ⟨q,hq,hq'⟩ := (list12_win_iff ha).mp hsmall
  have he : j+1 = i :=
    hp'.symm.trans ((hmin _ _ _ hp).trans ((hmin _ _ _ hq).symm.trans hq'))
  omega

/-- One dimension and one support threshold work simultaneously for all
the orders where the minimum feasible support rule fails. -/
theorem cut18_exact :
    ∃ j, 2 ≤ j ∧ ∃ z ∈ Icc 0 (orbit11UniformWidth j),
    ∃ c ∈ Ico (1:ℝ) triadOrder, orbit12Cut (j+1) j z = c ∧ Cut18Bounds c ∧
      ∀ α : ℝ, 1 < α →
        (Cut18Minimal α ↔ c < α) ∧ (Cut18Tie j α ↔ α ≤ c) := by
  obtain ⟨j,hj,z,hz,hb,hu⟩ := cut18_adjacent
  have h₁ := (orbit12_cut_bounds (by omega : 0 < j) (Nat.le_succ j) hz.2).1
  refine ⟨j,hj,z,hz,_,⟨h₁,hu⟩,rfl,hb,?_⟩
  intro α ha
  have hbig := cut18_above ha hb
  have hsmall := cut18_ties_below hj hz ha
  exact ⟨⟨fun hm => lt_of_not_ge fun he => (hsmall he).not_minimal ha hm,hbig⟩,
    ⟨fun ht => le_of_not_gt fun he => ht.not_minimal ha (hbig he),hsmall⟩⟩

end Selection
