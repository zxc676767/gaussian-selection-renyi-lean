import Run18QuotaHead
import Run18QuotaProfile

/-! A binary comparison law in every ambient dimension. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {i j : Fin n} {u a : ℝ}

theorem quota18_values (hij : i ≠ j) (t : ℝ) :
    quota18Vec i j t i = 1-t ∧ quota18Vec i j t j = t ∧
    ∀ k, k ≠ i → k ≠ j → quota18Vec i j t k = 0 := by
  simp [quota18Vec,mix18P,Pi.single_apply,hij,hij.symm]
  intro k hi hj
  simp [hi,hj]

theorem quota18_pair_sum (hij : i ≠ j) (u : ℝ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ k, f (quota18Vec i j u k) = f u + f (1-u) := by
  obtain ⟨hi,hj,hk⟩ := quota18_values hij u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),hj,
    Finset.sum_eq_single i,hi]
  · intro k hm hn
    rw [hk k hn (Finset.mem_erase.mp hm).1,hf]
  · simp [hij]

theorem quota18_pair_entropy (hij : i ≠ j) (ha : 1 < a) (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    -log (1-u) ≤ entropy a (quota18Vec i j u) ∧
    entropy a (quota18Vec i j u) < log 2 := by
  have hv : u < 1 := by linarith only [hu.2]
  have hl := quota18_vec_law i j (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1.le,hv.le⟩)
  have hh : 0 < 1-u := sub_pos.mpr hv
  have hc := quota18_cap ha hl Finset.univ (v := 1-u) (by
    intro k _
    obtain ⟨hi,hj,hk⟩ := quota18_values hij u
    by_cases h : k = i
    · rw [h,hi]
    by_cases e : k = j
    · rw [e,hj]
      linarith only [hu.2]
    rw [hk k h e]
    exact hh.le)
  rw [hl.2,mul_one] at hc
  constructor
  · rw [entropy,le_div_iff_of_neg (sub_neg.mpr ha)]
    have h := Real.log_le_log (power_sum_pos hl a) hc
    rw [Real.log_rpow hh] at h
    exact h.trans_eq (by ring)
  have hlt := quota18_power (x := 1/2) ha hu.1.le hv.le
    ⟨hu.2,by linarith only [hu.2]⟩
  rw [show (1:ℝ)-1/2=1/2 by norm_num,quota18_factor ha (by norm_num : (0:ℝ) ≤ 1/2)] at hlt
  have hs : ((1:ℝ)/2)^(a-1) < u^a + (1-u)^a := by linarith
  have he := Real.log_lt_log (by positivity) hs
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 1/2),one_div,log_inv] at he
  rw [entropy,div_lt_iff_of_neg (sub_neg.mpr ha),quota18_pair_sum hij u
    (f := fun v => v^a) (Real.zero_rpow (zero_lt_one.trans ha).ne')]
  exact lt_of_eq_of_lt (by ring) he

end Selection
