import OddsDefs

/-!
# Global sign from a monotone derivative threshold

Only the order of g matters. Continuity or surjectivity of g is not needed.
The two limiting values of f rule out one-sided monotonicity on the full ray.
-/
open Filter
open scoped Topology
namespace BinaryTest

variable {f g : ℝ → ℝ} {p : ℝ}

/-- An increasing comparison curve gives a strictly negative gap. -/
theorem shape_mono (hg : StrictMonoOn g (Set.Ioi 0))
    (hf : Continuous f) (h0 : f 0 = 0) (hlim : Tendsto f atTop (𝓝 0))
    (hd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ f s ∧
      (deriv f s < 0 ↔ g s < p) ∧ (0 < deriv f s ↔ p < g s)) :
    (∀ s : ℝ, 0 < s → f s < 0) ∧ ∃ s : ℝ, 0 < s ∧ g s < p := by
  have hneg : ∀ s : ℝ, 0 < s → f s < 0 := by
    intro s hs
    rcases le_or_gt (g s) p with hl | hr
    · have hdec : StrictAntiOn f (Set.Icc 0 s) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuousOn ?_
        intro x hx
        rw [interior_Icc, Set.mem_Ioo] at hx
        exact (hd x hx.1).2.1.mpr ((hg hx.1 hs hx.2).trans_le hl)
      exact (hdec ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs).trans_eq h0
    · have hinc : StrictMonoOn f (Set.Ici s) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _) hf.continuousOn ?_
        intro x hx
        rw [interior_Ici, Set.mem_Ioi] at hx
        exact (hd x (hs.trans hx)).2.2.mpr (hr.trans (hg hs (hs.trans hx) hx))
      have hstep : s < s + 1 := by linarith
      have hle : f (s+1) ≤ 0 := by
        apply ge_of_tendsto hlim
        exact (eventually_ge_atTop (s+1)).mono fun x hx =>
          hinc.monotoneOn (Set.mem_Ici.mpr hstep.le) (Set.mem_Ici.mpr (hstep.le.trans hx)) hx
      exact (hinc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hstep.le) hstep).trans_le hle
  refine ⟨hneg, ?_⟩
  by_contra! hn
  have hinc : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hf.continuousOn ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact (hd x hx).2.2.mpr ((hn _ (half_pos hx)).trans_lt
      (hg (half_pos hx) hx (half_lt_self hx)))
  exact (hneg 1 zero_lt_one).not_le
    (h0.symm.trans_le (hinc.monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr zero_le_one) zero_le_one))

/-- Reversing the comparison curve reverses the sign of the gap. -/
theorem shape_anti (hg : StrictAntiOn g (Set.Ioi 0))
    (hf : Continuous f) (h0 : f 0 = 0) (hlim : Tendsto f atTop (𝓝 0))
    (hd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ f s ∧
      (deriv f s < 0 ↔ g s < p) ∧ (0 < deriv f s ↔ p < g s)) :
    (∀ s : ℝ, 0 < s → 0 < f s) ∧ ∃ s : ℝ, 0 < s ∧ p < g s := by
  have hg' : StrictMonoOn (-g) (Set.Ioi 0) := by
    intro x hx y hy hxy
    exact neg_lt_neg (hg hx hy hxy)
  have h0' : (-f) 0 = 0 := by simp [h0]
  have hlim' : Tendsto (-f) atTop (𝓝 0) := by simpa using hlim.neg
  have hd' : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ (-f) s ∧
      (deriv (-f) s < 0 ↔ (-g) s < -p) ∧ (0 < deriv (-f) s ↔ -p < (-g) s) := by
    intro s hs
    obtain ⟨hdf,hl,hr⟩ := hd s hs
    have he : deriv (-f) s = -deriv f s := hdf.hasDerivAt.neg.deriv
    refine ⟨hdf.neg, ?_⟩
    rw [he, Pi.neg_apply, neg_lt_zero, neg_lt_neg_iff, neg_pos, neg_lt_neg_iff]
    exact ⟨hr,hl⟩
  simpa using shape_mono hg' hf.neg h0' hlim' hd'

end BinaryTest

