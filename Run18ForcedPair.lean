import Run18ForcedSet

/-! A single pair of entropy levels, independent of dimension, works
for every minimizing law. The comparison at these levels is strict. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {b c ε : ℝ}

theorem Drop18Window.force (s : Drop18Window b ε) (hc : 0 ≤ c)
    (hu : floor18Z+c+3*ε ≤ dagger18Z) (hn : 1 < n)
    (ht : floor18Z+c+3*ε ≤ floor18U n b) :
    n ∈ forced18Fixed b c := by
  letI : NeZero n := ⟨by omega⟩
  refine ⟨hn,inferInstance,s.early,s.late,drop18_mid.2.le.trans (drop18_log hn),?_⟩
  intro p q hp hq
  have h := s.lower hp hq
  unfold drop18L at h
  rw [min_eq_right (show floor18Z ≤ floor18U n b by linarith only [ht,hc,s.err])] at h
  have he : c < 2*b*log (drop18Ratio p q) := by linarith only [le_min ht hu,h]
  change exp (c/(2*b)) < drop18Ratio p q
  have hb := s.pos
  rw [←lt_log_iff_exp_lt (drop18_ratio hp.1 hq.1 b).1,div_lt_iff₀ (by positivity),mul_comm]
  exact he

theorem Drop18Window.tail (s : Drop18Window b ε) (hc : 0 ≤ c)
    (hu : floor18Z+c+3*ε ≤ dagger18Z) (hn : 1 < n)
    (ht : floor18Z+c+3*ε ≤ floor18U n b) :
    n ∈ forced18Tail (forced18Fixed b c) := by
  intro m hm
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb := s.pos
  exact s.force hc hu (hn.trans_le hm) (ht.trans (mul_le_mul_of_nonneg_left
    (log_le_log h₀ (Nat.cast_le.mpr hm)) (by positivity)))

end Selection
