import Orbit12Gap
import Orbit12Move

/-! A full-support tie with a uniquely winning smaller uniform law
forces strict separation immediately to the right, even at an isolated order. -/
noncomputable section
open Real Set
namespace Selection

variable {n d k : ℕ} [NeZero n] [NeZero d] {α w : ℝ} {p : Fin n → ℝ}

theorem orbit12_compass (ha : 1 < α) {q : Fin d → ℝ}
    (hp : Orbit12Winner false α w p) (hq : Orbit12Winner false α w q)
    (hc : (positiveSupport p).card ≤ d) : entropy α p ≤ entropy α q := by
  obtain ⟨u,hu,he⟩ := rank_copy hp.1 hc
  have hw := (he.width_eq hp.1 hu).symm.trans hp.2.1
  have hm : IsMaxOn (entropy α) {x | Law x ∧ gaussianWidth x = w} q := hq.2.2
  exact (he.entropy_eq hp.1 hu ha).trans_le (isMaxOn_iff.mp hm u ⟨hu,hw⟩)

theorem orbit12_tie (ha : 1 < α) (hk : 0 < k) (hd : k < d) (hn : d ≤ n)
    (ho : Orbit12Only d α k)
    (hp : Orbit12Winner false α (orbit11UniformWidth k) p)
    (hpos : ∀ i, 0 < p i) (he : entropy α p = log k)
    (hcap : orbit11UniformWidth k < w) :
    ∃ v ∈ Ioo (orbit11UniformWidth k) (orbit11UniformWidth d),
      v < w ∧ Orbit12Above n α v d := by
  obtain ⟨hw,hop⟩ := (orbit12_dual ha).mp hp
  obtain ⟨c,hc⟩ := min_solution ha hp.1 hop.2.1 hop.2.2
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hU : entropy α p < log n :=
    he.trans_lt (log_lt_log hk' (by exact_mod_cast (hd.trans_le hn)))
  obtain ⟨M,hM,hmove⟩ := hc.move12 ha hpos hU
  obtain ⟨B,hB,hgap⟩ := ho.right ha hk hd.le hM
  have hB' : gaussianWidth p < min B (min w (orbit11UniformWidth d)) :=
    hw.trans_lt (lt_min hB (lt_min hcap (orbit12_uniform_lt hk hd)))
  have hH : entropy α p < log (↑(k+1):ℝ) :=
    he.trans_lt (log_lt_log hk' (by exact_mod_cast Nat.lt_succ_self k))
  obtain ⟨q,hq,hgain,hhi,hbw,hsmall⟩ := hmove _ _ hB' hH
  have hq' : entropy α q ∈ Icc 0 (log n) := ⟨entropy_nonneg hq ha,entropy_le_log hq ha⟩
  let v := orbit11Answer false n α (entropy α q)
  have hv : v ≤ gaussianWidth q := orbit11_min_bound ha hq rfl
  have h0 : orbit11UniformWidth k < v := by
    rw [← hw,←hop.width12 ha]
    exact orbit12_order n false ha ⟨entropy_nonneg hp.1 ha,hU.le⟩ hq' hgain
  have hbw' := lt_min_iff.mp hbw
  obtain ⟨hcap',hd'⟩ := lt_min_iff.mp hbw'.2
  refine ⟨v,⟨h0,hv.trans_lt hd'⟩,hv.trans_lt hcap',?_⟩
  intro r hr
  apply lt_of_not_ge
  intro hs
  obtain ⟨t,ht,_⟩ := orbit12_restrict ha hn hr hs
  have hqr : entropy α r = entropy α q :=
    (hr.level ha).symm.trans (orbit12_left false ha hq')
  have htd : (positiveSupport t).card ≤ d := by simpa using (positiveSupport t).card_le_univ
  have htr : entropy α t = entropy α r := le_antisymm
    (orbit12_compass ha ht hr (htd.trans hn)) (orbit12_compass ha hr ht hs)
  have he' := htr.trans hqr
  have hlo := he.symm.trans_lt (hgain.trans_eq he'.symm)
  have hh := hgap t ((orbit12_dual ha).mp ht).2 hlo (he'.trans_lt hhi)
    (ht.2.1.trans_le hv |>.trans_lt hbw'.1)
  have hs' : ∑ i, t i ^ α = ∑ i, q i ^ α :=
    ((entropy_fiber_eq_power ht.1 ha _).mp he').trans
      ((entropy_fiber_eq_power hq ha _).mp rfl).symm
  rw [hs',ht.2.1] at hh
  rw [hw,(entropy_fiber_eq_power hp.1 ha _).mp he] at hsmall
  exact (hh.trans_le hv).not_le hsmall.le

end Selection
