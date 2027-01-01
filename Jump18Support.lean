import Jump18Band
import List12One

/-! All winning support sizes above the dimension cutoff. -/
noncomputable section
open Real Set
namespace Selection

variable {n d r : ℕ} [NeZero n] [NeZero d] {a α h : ℝ}

theorem jump18_exists (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ r, List12Win n α h r := by
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) false ha hh
  exact ⟨_,(list12_win_iff ha).mpr ⟨q,hq,rfl⟩⟩

omit [NeZero d] in
theorem jump18_dichotomy (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hr : List12Win n α h r) :
    ⌈exp h⌉₊ ≤ r ∧ (r = ⌈exp h⌉₊ ∨ r ≤ d) := by
  have hα := ha.trans_le hh
  obtain ⟨p,hp,rfl⟩ := (list12_win_iff hα).mp hr
  have ht := entropy_support_lower_bound hp.1 hα
  rw [hp.2.1] at ht
  refine ⟨ht,?_⟩
  by_cases hs : smallEnd p
  · exact Or.inl (smallEnd_support hα hp.1 hp.2.1 hs)
  exact Or.inr ((rank_min_law hα hp.1 hp.2.1 hp.2.2 hs).1.trans
    ((cut18_dim_le ha hh).trans hc))

theorem jump18_wins (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hd : d ≤ n) (hh' : h ∈ Icc 0 (log n)) (hl : h ≤ log d) :
    List12Win n α h r ↔ List12Win d α h r := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlim : ⌈exp h⌉₊ ≤ d := Nat.ceil_le.mpr
    ((exp_le_exp.mpr hl).trans_eq (exp_log hd'))
  have hb (k : ℕ) (hw : List12Win n α h k) : k ≤ d :=
    (jump18_dichotomy ha hh hc hw).2.elim (fun he => he.trans_le hlim) id
  constructor
  · intro hr
    exact ⟨hr.1.change (hb _ hr),fun s hs => hr.2 s (hs.change (hs.2.1.trans hd))⟩
  intro hr
  obtain ⟨k,hk⟩ := jump18_exists (ha.trans_le hh) hh'
  exact ⟨hr.1.change (hr.1.2.1.trans hd),
    fun s hs => (hr.2 k (hk.1.change (hb k hk))).trans (hk.2 s hs)⟩

theorem jump18_supports (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hd : d ≤ n) (hh' : h ∈ Icc 0 (log n)) :
    Orbit11Supports false n α h =
      if h ≤ log d then Orbit11Supports false d α h else {⌈exp h⌉₊} := by
  have hα := ha.trans_le hh
  ext r
  rw [list12_size_iff hα]
  split_ifs with hl
  · rw [list12_size_iff hα]
    exact jump18_wins ha hh hc hd hh' hl
  have hd' := (Nat.cast_pos.mpr (NeZero.pos d) : (0:ℝ) < d)
  have ht : d < ⌈exp h⌉₊ := Nat.lt_ceil.mpr
    ((exp_log hd').symm.trans_lt (exp_lt_exp.mpr (lt_of_not_ge hl)))
  have he (k : ℕ) (hw : List12Win n α h k) : k = ⌈exp h⌉₊ := by
    obtain ⟨hm,hdm⟩ := jump18_dichotomy ha hh hc hw
    omega
  rw [Set.mem_singleton_iff]
  refine ⟨he r,?_⟩
  intro hr
  obtain ⟨k,hk⟩ := jump18_exists hα hh'
  rwa [hr,← he k hk]

end Selection

