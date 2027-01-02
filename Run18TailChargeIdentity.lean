import Run18TailChargeAtom

/-! Exact error after summing the tail charges and subtracting
the normalized power deficit of the whole probability vector. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

theorem tailcharge18_identity (hp : Law p) (hu : 0 < u)
    (he : entropy (1+u) p = h) (j : Fin (n+1)) :
    tailcharge18E p j u h = tailcharge18A u (p j) / centerlaw18R u := by
  have hr := centerlaw18_radius u
  have hx := hp.2
  have ht := tailmass18_power hp hu he
  rw [Fin.sum_univ_succAbove p j] at hx
  rw [Fin.sum_univ_succAbove (fun i => p i^(1+u)) j] at ht
  have hs : centerlaw18R u * (∑ k, tailcost18C u
      (tailmass18Delete p j (centerlaw18R u) k)) =
      (1+u)*(∑ k, p (j.succAbove k)) - ∑ k, p (j.succAbove k)^(1+u) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => tailcharge18_atom u (hp.1 _)
  apply (eq_div_iff hr.ne').mpr
  rw [mul_comm,tailcharge18E,mul_sub,hs,tailcharge18B,mul_div_cancel₀ _ hr.ne',tailcharge18A]
  linarith only [ht,congrArg (fun t : ℝ => (1+u)*t) hx]

theorem tailcharge18_error (hp : Law p) (hu : 0 < u) (hv : u ≤ 1)
    (he : entropy (1+u) p = h) (j : Fin (n+1)) :
    0 ≤ tailcharge18E p j u h ∧
    tailcharge18E p j u h ≤ u*(1-p j)^2 / centerlaw18R u := by
  have hr := (centerlaw18_radius u).le
  obtain ⟨hl,hh⟩ := tailcharge18_top hu hv (hp.1 j)
  rw [tailcharge18_identity hp hu he]
  exact ⟨div_nonneg hl hr,div_le_div_of_nonneg_right hh hr⟩

end Selection
