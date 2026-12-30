import Cap10Weight

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_tilt_shape {x A : ℝ} {p f W : ℝ → ℝ} (h : Cap10Law x p)
    (hl : ∀ t, (∃ u < t, 0 < p u) → log (p t) = f (osc9Z x t))
    (ha : 0 < A) (hw : ∀ z ∈ mix9Domain x p, 0 < W z)
    (hc : ConcaveOn ℝ (mix9Domain x p) (fun z => f z+log (W z)))
    (hm : MonotoneOn (fun z => f z+log (W z)) (mix9Domain x p)) :
    Monotone (cap10Tilt x p W A) ∧ (∀ t, 0 ≤ cap10Tilt x p W A t) ∧
    Cap10Bend x (cap10Tilt x p W A) := by
  let q := cap10Tilt x p W A
  have he (t : ℝ) (ht : cap10Free p t) :
      0 < q t ∧ log (q t) = f (osc9Z x t)+log (W (osc9Z x t))-log A := by
    have hv := hw _ ⟨t,rfl,ht⟩
    have hp : 0 < p t := by
      obtain ⟨u,hu,hs⟩ := ht
      exact hs.trans_le (h.mono hu.le)
    unfold q cap10Tilt
    rw [indicator_of_mem (show t ∈ {u | cap10Free p u} from ht)]
    refine ⟨div_pos (mul_pos hp hv) ha,?_⟩
    rw [Real.log_div (mul_pos hp hv).ne' ha.ne',Real.log_mul hp.ne' hv.ne',hl t ht]
  have hz (t : ℝ) (ht : ¬ cap10Free p t) : q t = 0 :=
    indicator_of_not_mem (show t ∉ {u | cap10Free p u} from ht) _
  have hn (t : ℝ) : 0 ≤ q t := by
    by_cases hv : cap10Free p t
    · exact (he t hv).1.le
    exact (hz t hv).ge
  have hu {a b : ℝ} (h0 : cap10Free p a) (hab : a ≤ b) : cap10Free p b := by
    obtain ⟨v,hv,hw⟩ := h0
    exact ⟨v,hv.trans_le hab,hw⟩
  refine ⟨?_,hn,?_⟩
  · intro a b hab
    by_cases h0 : cap10Free p a
    · have hb := hu h0 hab
      apply (log_le_log_iff (he a h0).1 (he b hb).1).mp
      rw [(he a h0).2,(he b hb).2]
      exact sub_le_sub_right (hm ⟨a,rfl,h0⟩ ⟨b,rfl,hb⟩ ((osc9_zmono x).monotone hab)) _
    exact (hz _ h0).trans_le (hn b)
  intro a b c hab hbc h1
  obtain ⟨u,hua,huq⟩ := h1
  have h0 : cap10Free p a := hu (a := u) (by
    by_contra hv
    exact huq.ne' (hz u hv)) hua.le
  have hb := hu h0 hab.le
  have h2 := hu hb hbc.le
  have ha' := osc9_zmono x hab
  have hb' := osc9_zmono x hbc
  have h3 := (div_le_div_iff₀ (sub_pos.mpr hb') (sub_pos.mpr ha')).mp
    (hc.slope_anti_adjacent ⟨a,rfl,h0⟩ ⟨c,rfl,h2⟩ ha' hb')
  change (log (q c) - log (q b))*_ ≤ (log (q b) - log (q a))*_
  rw [(he c h2).2,(he b hb).2,(he a h0).2,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact h3

end Selection
