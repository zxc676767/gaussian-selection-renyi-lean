import Run18TailCostCompare

/-! A common lower bound on the centered derivative gives a linear lower bound on the cost down to the zero face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinycost18_mean (hu : 0 < u) (hy : 0 < y) (hx : centerlaw18R u * y < 1) :
    ∃ z ∈ Ioo (0:ℝ) y, tailtay18T u (-log z) = tailcost18U u y / y := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (tailcost18U u)
    (fun z => tailtay18T u (-log z)) hy (tailcost18_cont hu hx)
    (fun z hz => tailcost18_deriv hu hz.1 (tailcost18_mem hx hz.2.le))
  rw [tailcost18_zero hu,sub_zero,sub_zero] at he
  exact ⟨z,hz,he⟩

theorem tinycost18_linear (hu : 0 < u) (ht : 0 ≤ t) (hk : 0 < centerlaw18K u)
    (hd : StrictMonoOn (centererr18D u) (Ici (centerlaw18K u)))
    (hy : y ∈ Icc (0:ℝ) (exp (-t))) :
    tailtay18T u t * y ≤ tailcost18U u y := by
  rcases hy.1.eq_or_lt with he|he
  · rw [← he,tailcost18_zero hu,mul_zero]
  have hx : centerlaw18R u * y < 1 := by
    have hr : centerlaw18R u < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hk)
    exact (mul_le_of_le_one_right (centerlaw18_radius u).le
      (hy.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))).trans_lt hr
  obtain ⟨z,hz,hg⟩ := tinycost18_mean hu he hx
  have hl := log_lt_log hz.1 (hz.2.trans_le hy.2)
  rw [log_exp] at hl
  apply (le_div_iff₀ he).mp
  rw [← hg,tailtay18T,tailtay18T]
  exact mul_le_mul_of_nonneg_left (hd.monotoneOn
    (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)) (by positivity)

end Selection
