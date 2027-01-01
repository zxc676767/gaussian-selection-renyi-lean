import Orbit12Rule

/-! The strict version of the cut test. It detects uniqueness of a
winning size, with any number of laws on that support. A unique size
remains unique on every shorter prefix in which it fits. -/
noncomputable section
open Real Set
namespace Selection

variable {n k d : ℕ} [NeZero n] {α w : ℝ}

def Orbit12Single (n : ℕ) [NeZero n] (α w : ℝ) (r : ℕ) :=
  Orbit12Size n α w r ∧ ∀ s, Orbit12Size n α w s → s = r

theorem Orbit12Single.restrict [NeZero d] (ha : 1 < α) (hd : d ≤ n) (hk : k ≤ d)
    (hs : Orbit12Single n α w k) : Orbit12Single d α w k := by
  obtain ⟨⟨p,hp,hc⟩,hu⟩ := hs
  have hpd := hc.trans_le hk
  obtain ⟨q,hq,hq'⟩ := orbit12_restrict ha hd hp hpd
  refine ⟨⟨q,hq,hq'.trans hc⟩,?_⟩
  rintro s ⟨r,hr,hr'⟩
  have hw : w ∈ Icc 0 (orbit11UniformWidth d) :=
    ⟨(orbit12_nonneg hp.1).trans_eq hp.2.1,hp.2.1.ge.trans (orbit12_reach (NeZero.pos d) hp.1 hpd)⟩
  have he := (orbit12_low_eq ha hd hw).mpr ⟨p,hp,hpd⟩
  obtain ⟨u,hu',hu''⟩ := orbit12_pad ha hd hw he hr
  exact hu s ⟨u,hu',hu''.trans hr'⟩

theorem orbit12_single_rule (ha : 1 < α) (hk : 0 < k) (hn : k+1 ≤ n) (hw : 0 ≤ w) :
    Orbit12Single n α w (k+1) ↔
      w ≤ orbit11UniformWidth (k+1) ∧ orbit12Cut n (k+1) w < α ∧
      (orbit11UniformWidth k < w ∨ α < orbit12Cut (k+1) k w) := by
  have hk' := Nat.succ_pos k
  constructor
  · intro hs
    have hw' : w ∈ Icc 0 (orbit11UniformWidth (k+1)) :=
      ⟨hw,((orbit12_size_rule ha hk hn hw).mp hs.1).1⟩
    refine ⟨hw'.2,lt_of_not_ge ?_,?_⟩
    · intro h
      obtain ⟨p,hp,hc⟩ := (orbit12_cut_big hk' hn hw' ha).mpr h
      exact (show k+1 < (positiveSupport p).card from hc).ne' (hs.2 _ ⟨p,hp,rfl⟩)
    apply or_iff_not_imp_left.mpr
    intro ht
    apply lt_of_not_ge
    intro h
    obtain ⟨q,hq,hc⟩ := (orbit12_cut_small hk (Nat.le_succ k) ⟨hw,not_lt.mp ht⟩ ha).mpr h
    have hq' := (hs.restrict ha hn le_rfl).2 _ ⟨q,hq,rfl⟩
    exact (Nat.lt_succ_self k).not_le (hq'.ge.trans hc)
  rintro ⟨hw',ht,hd⟩
  have hsize := (orbit12_size_rule ha hk hn hw).mpr
    ⟨hw',ht.le,hd.imp_right (fun h => h.le)⟩
  refine ⟨hsize,?_⟩
  rintro s ⟨p,hp,rfl⟩
  have hs : (positiveSupport p).card ≤ k+1 := by
    by_contra! h
    exact ht.not_le ((orbit12_cut_big hk' hn ⟨hw,hw'⟩ ha).mp ⟨p,hp,h⟩)
  have hs' : k < (positiveSupport p).card := by
    by_contra! h
    have hle := hp.2.1.ge.trans (orbit12_reach hk hp.1 h)
    obtain ⟨q,hq,hc⟩ := orbit12_restrict ha hn hp hs
    exact (hd.resolve_left (not_lt.mpr hle)).not_le
      ((orbit12_cut_small hk (Nat.le_succ k) ⟨hw,hle⟩ ha).mp ⟨q,hq,hc.trans_le h⟩)
  omega

end Selection
