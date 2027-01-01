import Orbit12Uniform

/-! The graph of the inverse lower problem is closed jointly in
the order and the law, away from order one, including all widths. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {α a b : ℝ} {p : Fin n → ℝ}

theorem orbit12_criterion (ha : 1 < α) (hp : Law p) :
    Orbit12Winner false α (gaussianWidth p) p ↔
       ∀ r : Fin n → ℝ, Law r →
        gaussianWidth p ≤ gaussianWidth r ∨ ∑ i, p i^α ≤ ∑ i, r i^α := by
  constructor
  · intro ho r hr
    rcases le_or_gt (entropy α r) (entropy α p) with h|h
    · exact Or.inr ((orbit12_power ha hr hp).mp h)
    exact Or.inl (gaussian_min_strict ha hp hr h ((orbit12_dual ha).mp ho).2.2.2).le
  intro ht
  refine ⟨hp,rfl,isMaxOn_iff.mpr ?_⟩
  rintro q ⟨hq,hw⟩
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  have hh : x ∈ Icc 0 (log n) :=
    ⟨(entropy_nonneg hp ha).trans hx.le,hx'.le.trans (entropy_le_log hq ha)⟩
  obtain ⟨r,hr,he,hm⟩ := orbit11_min_achieved ha hh
  have h1 := gaussian_min_strict ha hr hq (he.trans_lt hx') (by rw [he];exact hm)
  have h2 := (ht r hr).resolve_left (h1.trans_eq hw).not_le
  exact hx.not_le (he.ge.trans ((orbit12_power ha hr hp).mpr h2))

theorem orbit12_graph (n : ℕ) [NeZero n] (ha : 1 < a) (b : ℝ) :
    IsCompact {z : ℝ × (Fin n → ℝ) | z.1 ∈ Icc a b ∧
      Orbit12Winner false z.1 (gaussianWidth z.2) z.2} := by
  let D := Icc a b ×ˢ {p : Fin n → ℝ | Law p}
  have hd : IsCompact D := isCompact_Icc.prod (isCompact_stdSimplex _)
  have hw : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => gaussianWidth z.2) D :=
    (gaussianWidth_continuous n).comp continuous_snd.continuousOn (fun _ h => h.2)
  have ha' (z : ℝ × (Fin n → ℝ)) (hz : z ∈ D) : 0 < z.1 :=
    zero_lt_one.trans (ha.trans_le hz.1.1)
  have he : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => ∑ i, z.2 i ^ z.1) D :=
    continuousOn_finset_sum _ (fun i _ => ((continuous_apply i).comp
      continuous_snd).continuousOn.rpow continuous_fst.continuousOn (fun z hz => Or.inr (ha' z hz)))
  let C := fun r : Fin n → ℝ =>
    {z ∈ D | gaussianWidth z.2 ≤ gaussianWidth r} ∪
    {z ∈ D | ∑ i, z.2 i ^ z.1 ≤ ∑ i, r i ^ z.1}
  have hc (r : Fin n → ℝ) : IsClosed (C r) := by
    have hr : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => ∑ i, r i ^ z.1) D :=
      continuousOn_finset_sum _ (fun i _ =>
        continuousOn_const.rpow continuous_fst.continuousOn (fun z hz => Or.inr (ha' z hz)))
    exact (hd.isClosed.isClosed_le hw continuousOn_const).union
      (hd.isClosed.isClosed_le he hr)
  have hS : {z : ℝ × (Fin n → ℝ) | z.1 ∈ Icc a b ∧
      Orbit12Winner false z.1 (gaussianWidth z.2) z.2} =
      D ∩ ⋂ r : Fin n → ℝ, ⋂ _ : Law r, C r := by
    ext z
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hz,ho⟩
      have hD : z ∈ D := ⟨hz,ho.1⟩
      refine ⟨hD,fun r hr => ?_⟩
      rcases (orbit12_criterion (ha.trans_le hz.1) ho.1).mp ho r hr with h|h
      · exact Or.inl ⟨hD,h⟩
      exact Or.inr ⟨hD,h⟩
    rintro ⟨hz,ht⟩
    refine ⟨hz.1,(orbit12_criterion (ha.trans_le hz.1.1) hz.2).mpr ?_⟩
    intro r hr
    rcases ht r hr with h|h
    · exact Or.inl h.2
    exact Or.inr h.2
  rw [hS]
  exact hd.inter_right (isClosed_iInter fun r => isClosed_iInter fun _ => hc r)

end Selection
