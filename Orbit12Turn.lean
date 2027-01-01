import Orbit12Rule

/-! Ordinary and forced reversals at prescribed entropies, with ties.
These tests use the weak and strict versions of the very same pair
of threshold inequalities. -/
noncomputable section
open Real Set
namespace Selection

variable {n k r : ℕ} [NeZero n] {α h x y : ℝ}

theorem orbit12_at_level (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    Orbit12Size n α (orbit11Answer false n α h) r ↔ List12Win n α h r := by
  obtain ⟨p,hp⟩ := orbit11_min_achieved ha hh
  have hw : orbit11Answer false n α h ∈ Icc 0 (orbit12Top n) := by
    rw [hp.width12 ha];exact orbit12_top hp.1
  rw [Orbit12Size,orbit12_max_entropy_sizes ha hw,orbit12_left false ha hh]

theorem orbit12_at_width (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hr : List12Win n α h r) :
    orbit11Answer false n α h ∈ Icc 0 (orbit11UniformWidth r) := by
  obtain ⟨p,hp,hc⟩ := (orbit12_at_level ha hh).mpr hr
  exact ⟨(orbit12_nonneg hp.1).trans_eq hp.2.1,hp.2.1.ge.trans (orbit12_reach hr.1.1 hp.1 hc.le)⟩

omit [NeZero n] in
theorem orbit12_at_two (hy : 0 < y) (hr : List12Win n α y r) : 2 ≤ r := by
  have he := (list12_slot_iff hy).mp hr.1
  have h : 1 < ⌈exp y⌉₊ := Nat.lt_ceil.mpr (by simpa using (one_lt_exp_iff.mpr hy))
  exact h.trans_le he.1

theorem orbit12_last (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ r, List12Win n α h r ∧ ∀ s, List12Win n α h s → s ≤ r := by
  classical
  obtain ⟨p,hp⟩ := orbit11_min_achieved ha hh
  have hr := (list12_win_iff ha).mpr (show ∃ q : Fin n → ℝ,
      Orbit11Opt false α h q ∧ (positiveSupport q).card = (positiveSupport p).card from
        ⟨p,hp,rfl⟩)
  let S := (Finset.range (n+1)).filter (List12Win n α h)
  have hs (r) : r ∈ S ↔ List12Win n α h r := by
    unfold S
    rw [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun t => t.2,fun t => ⟨Nat.lt_succ_of_le t.1.2.1,t⟩⟩
  have hS : S.Nonempty := ⟨_,(hs _).mpr hr⟩
  exact ⟨S.max' hS,(hs _).mp (S.max'_mem hS),fun s ht => S.le_max' _ ((hs s).mpr ht)⟩

theorem orbit12_level_side (big : Bool) (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    Orbit12Side big n k α (orbit11Answer false n α h) ↔
      ∃ r, List12Win n α h r ∧ if big then k < r else r ≤ k := by
  constructor
  · rintro ⟨p,hp,hc⟩
    exact ⟨_,(orbit12_at_level ha hh).mp ⟨p,hp,rfl⟩,hc⟩
  rintro ⟨r,hr,hc⟩
  obtain ⟨p,hp,hs⟩ := (orbit12_at_level ha hh).mpr hr
  exact ⟨p,hp,by rw [hs];exact hc⟩

theorem orbit12_reverse_iff (ha : 1 < α) (hx : x ∈ Icc 0 (log n))
    (hy : y ∈ Icc 0 (log n)) (hxy : x < y) :
    (∃ r s, List12Win n α x r ∧ List12Win n α y s ∧ s < r) ↔
      ∃ k : ℕ, 2 ≤ k ∧ k < n ∧ orbit11Answer false n α y ≤ orbit11UniformWidth k ∧
        α ≤ orbit12Cut n k (orbit11Answer false n α x) ∧
        orbit12Cut n k (orbit11Answer false n α y) ≤ α := by
  have ht := orbit12_order n false ha hx hy hxy
  constructor
  · rintro ⟨r,s,hr,hs,hsr⟩
    have hw := orbit12_at_width ha hy hs
    have hv : orbit11Answer false n α x ∈ Icc 0 (orbit11UniformWidth s) :=
      ⟨(orbit12_at_width ha hx hr).1,ht.le.trans hw.2⟩
    exact ⟨s,orbit12_at_two (hx.1.trans_lt hxy) hs,hsr.trans_le hr.1.2.1,hw.2,
      (orbit12_cut_big hs.1.1 hs.1.2.1 hv ha).mp
        ((orbit12_level_side true ha hx).mpr ⟨r,hr,hsr⟩),
      (orbit12_cut_small hs.1.1 hs.1.2.1 hw ha).mp
        ((orbit12_level_side false ha hy).mpr ⟨s,hs,le_rfl⟩)⟩
  rintro ⟨k,hk,hn,hw,h1,h2⟩
  obtain ⟨r,hr,_⟩ := orbit12_last ha hx
  have hv := (orbit12_at_width ha hx hr).1
  have hk' : 0 < k := by omega
  obtain ⟨a,ha',ha''⟩ := (orbit12_level_side true ha hx).mp
    ((orbit12_cut_big hk' hn.le ⟨hv,ht.le.trans hw⟩ ha).mpr h1)
  obtain ⟨b,hb,hb'⟩ := (orbit12_level_side false ha hy).mp
    ((orbit12_cut_small hk' hn.le ⟨hv.trans ht.le,hw⟩ ha).mpr h2)
  exact ⟨a,b,ha',hb,(show b ≤ k from hb').trans_lt ha''⟩

end Selection
