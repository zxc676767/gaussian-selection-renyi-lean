import Run18PeakPairBase

/-! Below unit rescaled follower mass, every large coordinate of an equal-tail law must have the unique leading label. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem peakpair18_flat [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (hy : trchart18Y n u h < 1) (hp : Law p) (he : entropy (1+u) p = h)
    (ht : TwoPattern p 1 n) : ¬ peakpair18Two p u := by
  obtain ⟨hz,hf⟩ := trchart18_exact n hu hh
  obtain ⟨σ,hσ⟩ := tailflat18_orbit (lt_add_of_pos_right _ hu) (NeZero.pos n)
    hp he ht (tailcurve18_law hz) hf (tailcurve18_pattern hz)
  have h0 (l : Fin (n+1)) (hl : centerlaw18R u ≤ tailcurve18P n u (trchart18Y n u h) l) :
      l = 0 := by
    cases l using Fin.cases with
    | zero => rfl
    | succ l =>
      rw [tailcurve18_succ] at hl
      exact False.elim (not_lt_of_ge hl (mul_lt_of_lt_one_right (centerlaw18_radius _) hy))
  rw [hσ]
  rintro ⟨i,j,hji,hi,hj⟩
  exact hji (σ.injective ((h0 _ hj).trans (h0 _ hi).symm))

end Selection
