import Run18AtlasSupport

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n d r : ℕ} [NeZero n] [NeZero d] {b x y : ℝ}

theorem atlas18_pair (strict : Bool) (hb : 0 < b) (hc : atlas18Base b ≤ d) (hd : d ≤ n)
    (hx : x ∈ Icc 0 (log d)) (hy : y ∈ Icc 0 (log d)) :
    List12RawPair strict n (1+b) x y ↔ List12RawPair strict d (1+b) x y := by
  have ha : 1 < 1+b := by linarith only [hb]
  have h := log_le_log (Nat.cast_pos.mpr (NeZero.pos d)) (Nat.cast_le.mpr hd)
  have lx (k : ℕ) := atlas18_wins (r := k) hb hc hd
    (show x ∈ Icc 0 (log n) from ⟨hx.1,hx.2.trans h⟩) hx.2
  have ly (k : ℕ) := atlas18_wins (r := k) hb hc hd
    (show y ∈ Icc 0 (log n) from ⟨hy.1,hy.2.trans h⟩) hy.2
  rw [←list12_raw_pair strict ha,←list12_raw_pair strict ha]
  simp only [Orbit12Pair,lx,ly]

omit [NeZero d] in
theorem atlas18_return (strict : Bool) (hb : 0 < b)
    (hx : x ∈ Icc 0 (log n)) (hy : y ∈ Icc 0 (log n)) (hxy : x < y)
    (hr : List12RawPair strict n (1+b) x y) :
    ⌈exp y⌉₊ < atlas18Base b := by
  have ha : 1 < 1+b := by linarith only [hb]
  have hh := (list12_raw_pair strict ha).mpr hr
  have h : ∃ r s, List12Win n (1+b) x r ∧ List12Win n (1+b) y s ∧ s < r := by
    unfold Orbit12Pair at hh
    split_ifs at hh
    · obtain ⟨r,hr⟩ := jump18_exists ha hx
      obtain ⟨s,hs⟩ := jump18_exists ha hy
      exact ⟨r,s,hr,hs,hh r s hr hs⟩
    exact hh
  obtain ⟨r,s,h1,h2,h3⟩ := h
  have hu := (atlas18_dichotomy hb le_rfl h2).1.trans_lt h3
  have he := (atlas18_dichotomy hb le_rfl h1).2
  exact hu.trans_le (he.resolve_left fun he' => hu.not_le
    (he'.trans_le (Nat.ceil_mono (exp_le_exp.mpr hxy.le))))

end Selection
