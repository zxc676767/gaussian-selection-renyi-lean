import Run18DropCompare

/-! The threshold set includes equality. The empty case has no role
in the limiting statement. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def drop18Dims (b c : ℝ) : Set ℕ :=
  {n | 1 < n ∧ ∃ hz : NeZero n, ∃ x ∈ @drop18Set n hz b, exp (c/(2*b)) ≤ x}

def drop18First (b c : ℝ) := sInf (drop18Dims b c)

variable {b ε c : ℝ} {n : ℕ}

theorem drop18_iff (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    exp (c/(2*b)) ≤ x ↔ c ≤ 2*b*log x := by
  rw [← le_log_iff_exp_le hx,div_le_iff₀ (by positivity),mul_comm (log x)]

theorem Drop18Window.necessary (s : Drop18Window b ε) (hc : 2*ε ≤ c)
    (hn : n ∈ drop18Dims b c) : floor18Z+c-2*ε < floor18U n b := by
  obtain ⟨_,hz,x,hx,he⟩ := hn
  letI : NeZero n := hz
  have hh := (drop18_iff s.pos (drop18_pos hx)).mp he
  have h := hh.trans_lt (s.comparison hx)
  unfold drop18L at h
  have ht : floor18Z ≤ floor18U n b := by
    by_contra! hu
    rw [min_eq_left hu.le,min_eq_left (hu.le.trans dagger18_point.bounds.1.le)] at h
    linarith only [h,hc]
  rw [min_eq_right ht] at h
  linarith only [h,min_le_left (floor18U n b) dagger18Z]

theorem Drop18Window.sufficient (s : Drop18Window b ε) (hc : 0 < c)
    (hu : floor18Z+c+3*ε ≤ dagger18Z) (hn : 1 < n)
    (ht : floor18Z+c+3*ε ≤ floor18U n b) : n ∈ drop18Dims b c := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,hp,hq,hr⟩ := s.sample hn
  have h := s.lower hp hq
  refine ⟨hn,inferInstance,drop18Ratio p q,hr,(drop18_iff s.pos (drop18_pos hr)).mpr ?_⟩
  unfold drop18L at h
  rw [min_eq_right (show floor18Z ≤ floor18U n b by linarith only [ht,hc,s.err])] at h
  linarith only [le_min ht hu,h]

end Selection
