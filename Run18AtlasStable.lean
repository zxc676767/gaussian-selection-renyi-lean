import Run18AtlasSupport

/-! Necessity as well as sufficiency of the cutoff. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Atlas18Stable (d : ℕ) [NeZero d] (b : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], d ≤ n → ∀ h ∈ Icc 0 (log (n:ℝ)),
    Orbit11Supports false n (1+b) h =
      if h ≤ log d then Orbit11Supports false d (1+b) h else {⌈exp h⌉₊}

variable {b : ℝ} {d : ℕ} [NeZero d]

theorem atlas18_stable (hb : 0 < b) :
    Atlas18Stable d b ↔ atlas18Base b ≤ d := by
  refine ⟨fun h => ?_,fun hc _ _ hd _ hh => atlas18_supports hb hc hd hh⟩
  rcases (atlas18_greatest hb).1 with he|⟨n,y,hw,hl⟩
  · exact he.trans_le (NeZero.pos d)
  have hn := hw.1.2.1
  by_cases hd : n ≤ d
  · exact hn.trans hd
  have hdn := le_of_not_ge hd
  letI : NeZero n := ⟨ne_of_gt ((NeZero.pos d).trans_le hdn)⟩
  have ha : 1 < 1+b := by linarith only [hb]
  have hy : y ∈ Icc 0 (log (n:ℝ)) := by
    have hs := hw.1.1
    have hi := log_le_log (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hn)
    rcases hw.1.2.2 with he|⟨hp,hu⟩
    · exact ⟨(log_nonneg (show (1:ℝ) ≤ atlas18Base b by exact_mod_cast hs)).trans_eq he.symm,he.trans_le hi⟩
    exact ⟨hp.le,hu.le.trans hi⟩
  have hm := (list12_size_iff ha).mpr hw
  rw [h n hdn y hy] at hm
  split_ifs at hm
  · exact ((list12_size_iff ha).mp hm).1.2.1
  exact False.elim (hl.ne' (Set.mem_singleton_iff.mp hm))

end Selection
