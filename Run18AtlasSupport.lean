import Run18AtlasBase
import List12One

/-! All winning support sizes, with ties, above the intrinsic cutoff. -/
noncomputable section
open Real Set
namespace Selection

variable {n d r : ℕ} [NeZero n] [NeZero d] {b h : ℝ}

omit [NeZero d] in
theorem atlas18_dichotomy (hb : 0 < b) (hc : atlas18Base b ≤ d)
    (hr : List12Win n (1+b) h r) :
    ⌈exp h⌉₊ ≤ r ∧ (r = ⌈exp h⌉₊ ∨ r ≤ d) := by
  have hα := (show 1 < 1+b by linarith only [hb])
  have hh := hr
  obtain ⟨p,hp,rfl⟩ := (list12_win_iff hα).mp hr
  have ht := entropy_support_lower_bound hp.1 hα
  rw [hp.2.1] at ht
  refine ⟨ht,?_⟩
  rcases ht.eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr (((atlas18_greatest hb).2 (Or.inr ⟨n,h,hh,he⟩)).trans hc)

theorem atlas18_wins (hb : 0 < b) (hc : atlas18Base b ≤ d)
    (hd : d ≤ n) (hh' : h ∈ Icc 0 (log n)) (hl : h ≤ log d) :
    List12Win n (1+b) h r ↔ List12Win d (1+b) h r := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlim : ⌈exp h⌉₊ ≤ d := Nat.ceil_le.mpr
    ((exp_le_exp.mpr hl).trans_eq (exp_log hd'))
  have hbound (k : ℕ) (hw : List12Win n (1+b) h k) : k ≤ d :=
    (atlas18_dichotomy hb hc hw).2.elim (fun he => he.trans_le hlim) id
  constructor
  · intro hr
    exact ⟨hr.1.change (hbound _ hr),fun s hs => hr.2 s (hs.change (hs.2.1.trans hd))⟩
  intro hr
  obtain ⟨k,hk⟩ := jump18_exists ((show 1 < 1+b by linarith only [hb])) hh'
  exact ⟨hr.1.change (hr.1.2.1.trans hd),
    fun s hs => (hr.2 k (hk.1.change (hbound k hk))).trans (hk.2 s hs)⟩

theorem atlas18_supports (hb : 0 < b) (hc : atlas18Base b ≤ d)
    (hd : d ≤ n) (hh' : h ∈ Icc 0 (log n)) :
    Orbit11Supports false n (1+b) h =
      if h ≤ log d then Orbit11Supports false d (1+b) h else {⌈exp h⌉₊} := by
  have hα := (show 1 < 1+b by linarith only [hb])
  ext r
  rw [list12_size_iff hα]
  split_ifs with hl
  · rw [list12_size_iff hα]
    exact atlas18_wins hb hc hd hh' hl
  have hd' := (Nat.cast_pos.mpr (NeZero.pos d) : (0:ℝ) < d)
  have ht : d < ⌈exp h⌉₊ := Nat.lt_ceil.mpr
    ((exp_log hd').symm.trans_lt (exp_lt_exp.mpr (lt_of_not_ge hl)))
  have he (k : ℕ) (hw : List12Win n (1+b) h k) : k = ⌈exp h⌉₊ := by
    obtain ⟨hm,hdm⟩ := atlas18_dichotomy hb hc hw
    omega
  rw [Set.mem_singleton_iff]
  refine ⟨he r,?_⟩
  intro hr
  obtain ⟨k,hk⟩ := jump18_exists hα hh'
  rwa [hr,← he k hk]

end Selection
