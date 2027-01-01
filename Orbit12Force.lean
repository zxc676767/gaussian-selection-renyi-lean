import Orbit12Turn

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {α x y : ℝ}

theorem orbit12_forced_iff (ha : 1 < α) (hx : x ∈ Icc 0 (log n))
    (hy : y ∈ Icc 0 (log n)) (hxy : x < y) :
    (∀ r s, List12Win n α x r → List12Win n α y s → s < r) ↔
      ∃ k : ℕ, 2 ≤ k ∧ k < n ∧ orbit11Answer false n α y ≤ orbit11UniformWidth k ∧
        α < orbit12Cut n k (orbit11Answer false n α x) ∧
        orbit12Cut n k (orbit11Answer false n α y) < α := by
  have ht := orbit12_order n false ha hx hy hxy
  obtain ⟨r,hr,_⟩ := orbit12_last ha hx
  have hv := (orbit12_at_width ha hx hr).1
  constructor
  · intro hf
    obtain ⟨s,hs,hm⟩ := orbit12_last ha hy
    have hw := orbit12_at_width ha hy hs
    have hu : orbit11Answer false n α x ∈ Icc 0 (orbit11UniformWidth s) :=
      ⟨hv,ht.le.trans hw.2⟩
    refine ⟨s,orbit12_at_two (hx.1.trans_lt hxy) hs,(hf r s hr hs).trans_le hr.1.2.1,
      hw.2,lt_of_not_ge ?_,lt_of_not_ge ?_⟩
    · intro hl
      obtain ⟨t,htt,hc⟩ := (orbit12_level_side false ha hx).mp
        ((orbit12_cut_small hs.1.1 hs.1.2.1 hu ha).mpr hl)
      exact (hf t s htt hs).not_le hc
    intro hl
    obtain ⟨t,htt,hc⟩ := (orbit12_level_side true ha hy).mp
      ((orbit12_cut_big hs.1.1 hs.1.2.1 hw ha).mpr hl)
    exact (show s < t from hc).not_le (hm t htt)
  rintro ⟨k,hk,hn,hw,h1,h2⟩ a b ha' hb
  have hk' : 0 < k := by omega
  have hleft : k < a := by
    apply lt_of_not_ge
    intro hc
    exact h1.not_le ((orbit12_cut_small hk' hn.le ⟨hv,ht.le.trans hw⟩ ha).mp
      ((orbit12_level_side false ha hx).mpr ⟨a,ha',hc⟩))
  have hright : b ≤ k := by
    apply le_of_not_gt
    intro hc
    exact h2.not_le ((orbit12_cut_big hk' hn.le ⟨hv.trans ht.le,hw⟩ ha).mp
      ((orbit12_level_side true ha hy).mpr ⟨b,hb,hc⟩))
  exact hright.trans_lt hleft

end Selection
