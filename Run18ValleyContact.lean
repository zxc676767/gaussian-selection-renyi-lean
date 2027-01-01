import Run18ValleyLevel
import Run18ValleyHeight

/-! A weak crossing exactly at the endpoint must be checked separately
when the low inversions have only an infimum. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {c : ℝ}

theorem valley18_rise (hc : c ≤ 2) :
    Anchor18Rise n c ↔ min c (relay18End n) ≤ valley18Level n := by
  rw [valley18_level,valley18_iff ((min_le_left _ _).trans hc)]
  rfl

theorem valley18_contact (hn : 2 ≤ n) (he : relay18End n < c) (hr : Anchor18Rise n c) :
    Anchor18Contact n ↔ Jump18Test false (n+1) (valley18End n) := by
  rw [valley18_end (by omega : 0 < n),← jump18_test false (anchor18_end hn)]
  constructor
  · exact fun h => h.jump hn
  intro h
  obtain ⟨k,hk,hd,u,v,hu,hv,hw,h₁,h₂⟩ := (relay18_cross false (anchor18_end hn)).mp h
  change orbit12Cut (n+1) k v ≤ relay18End n at h₂
  have hd' := Nat.le_of_lt_succ hd
  refine ⟨k,hk,hd',u,v,hu,hv,hw,h₁,h₂.eq_or_lt.resolve_right ?_⟩
  intro ht
  exact (hr k hk hd' u v hu hv hw (lt_min (ht.trans he) ht)).not_le (h₂.trans h₁)

end Selection
