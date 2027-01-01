import Run18FloorTarget

/-! The distinguished label can be smaller than the common mass.
Its distance to the largest atom is at most the reciprocal of the
number of ordinary labels. -/
noncomputable section
open Real Set
namespace Selection

variable {n r : ℕ} [NeZero n] {p : Fin n → ℝ} {q : Fin r → ℝ}
  {i : Fin r} {c b h : ℝ}

theorem Floor18Atom.head (s : Floor18Atom q i c) (hr : 1 < r) (hp : Law p)
    (hh : SameMasses p q) :
    q i ≤ topValue p ∧ topValue p ≤ q i + 1/(↑(r-1 : ℕ) : ℝ) := by
  have hm : 0 < (↑(r-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := (s.mass hr).2
  have he : c ≤ 1/(↑(r-1 : ℕ) : ℝ) :=
    (le_div_iff₀ hm).mpr (by rw [mul_comm,hl];exact sub_le_self _ (s.pos i).le)
  obtain ⟨e,heq⟩ := hh
  let a : ↥(positiveSupport q) := ⟨i,mem_positiveSupport.mpr (s.pos i)⟩
  have hy : p (e.symm a) = q i := by rw [heq,e.apply_symm_apply]
  refine ⟨hy.symm.trans_le (le_topValue _ _),topValue_le ?_⟩
  intro j
  have hu := (s.pos i).le
  rcases (hp.1 j).eq_or_lt with hj|hj
  · rw [←hj]
    exact add_nonneg hu (one_div_pos.mpr hm).le
  let v : ↥(positiveSupport p) := ⟨j,mem_positiveSupport.mpr hj⟩
  have hv : p j = q (e v) := heq v
  rw [hv]
  by_cases ht : (e v).val = i
  · rw [ht]
    exact le_add_of_nonneg_right (one_div_pos.mpr hm).le
  rw [s.flat _ ht]
  exact he.trans (le_add_of_nonneg_left hu)

theorem floor18_recip {m : ℕ} (hm : 1 < m) (hb : 0 < b) :
    1/(m:ℝ) ≤ 2*b/floor18U m b := by
  rw [div_le_div_iff₀ (by positivity) (floor18_u_pos hm hb),one_mul]
  exact mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)) (by positivity)

end Selection
