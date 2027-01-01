import Run18GibbsLaw

/-! Differentiation along a curve of log weights. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ}

theorem gibbs18_Z (n : ℕ) : Continuous (gibbs18Z (n := n)) :=
  continuous_finset_sum _ (fun i _ => (Real.continuous_exp.comp (continuous_apply i)))

variable [NeZero n]

theorem gibbs18_W (i : Fin n) : Continuous (fun x => gibbs18W x i) :=
  (Real.continuous_exp.comp (continuous_apply i)).div (gibbs18_Z n) (fun x => (gibbs18_pos x).ne')

theorem gibbs18_F (n : ℕ) [NeZero n] : Continuous (gibbs18F (n := n)) :=
  (gibbs18_Z n).log (fun x => (gibbs18_pos x).ne')

theorem gibbs18_M (v : Fin n → ℝ) : Continuous (fun x => gibbs18Mean x v) :=
  continuous_finset_sum _ (fun i _ => (gibbs18_W i).mul continuous_const)

variable {t : ℝ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}

theorem gibbs18_exp (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => gibbs18Z (x s)) (gibbs18Z (x t) * gibbs18Mean (x t) v) t := by
  have hh : gibbs18Z (x t) * gibbs18Mean (x t) v = ∑ i, exp (x t i)*v i := by
    unfold gibbs18Mean gibbs18W
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [← mul_assoc,mul_div_cancel₀ _ (gibbs18_pos _).ne'])
  rw [hh]
  exact HasDerivAt.sum (u := Finset.univ) (A := fun i s => exp (x s i))
    (fun i _ => (hx i).exp)

theorem gibbs18_diff (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => gibbs18F (x s)) (gibbs18Mean (x t) v) t := by
  have h := (gibbs18_exp hx).log (gibbs18_pos (x t)).ne'
  rwa [mul_div_cancel_left₀ _ (gibbs18_pos _).ne'] at h

theorem gibbs18_weight (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) (i : Fin n) :
    HasDerivAt (fun s => gibbs18W (x s) i)
      (gibbs18W (x t) i * (v i-gibbs18Mean (x t) v)) t := by
  have hp := gibbs18_pos (x t)
  convert ((hx i).exp.div (gibbs18_exp hx) hp.ne') using 1
  unfold gibbs18W
  field_simp
  ring

end Selection
