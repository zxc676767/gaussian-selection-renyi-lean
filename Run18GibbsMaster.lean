import Run18GibbsColumn

/-! Gaussian integration by parts for the finite Gibbs law.
Only the coordinate derivative condition on the logits is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} [NeZero n] {A : Fin n → Fin m → ℝ}
  {X : (Fin m → ℝ) → Fin n → ℝ} {c : ℝ}

theorem gibbs18_master (hx : Continuous X) (hd : Gibbs18Slices X A c) :
    (∫ z, gibbs18Mean (X z) (gibbs18Lin A z) ∂gaussianSpace m) =
      c * ∫ z, gibbs18Energy (X z) A ∂gaussianSpace m := by
  have hg (l : Fin m) (_ : l ∈ Finset.univ) :
      Integrable (fun z => ∑ i, gibbs18W (X z) i * z l * A i l) (gaussianSpace m) :=
    integrable_finset_sum _ (fun i _ => (gibbs18_wint hx i l).mul_const (A i l))
  have hh (l : Fin m) (_ : l ∈ Finset.univ) :
      Integrable (fun z => gibbs18Var (X z) (fun i => A i l)) (gaussianSpace m) :=
    integrable_finset_sum _ (fun i _ =>
      (gibbs18_hint hx i (fun j => A j l)).mul_const (A i l))
  simp_rw [gibbs18_expand,gibbs18Energy]
  rw [integral_finset_sum _ hg,integral_finset_sum _ hh,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => gibbs18_column hx hd l)

theorem gibbs18_affine (A : Fin n → Fin m → ℝ) (d : Fin n → ℝ) (c : ℝ) :
    (∫ z, gibbs18Mean (fun i => c*gibbs18Lin A z i+d i) (gibbs18Lin A z) ∂gaussianSpace m) =
      c * ∫ z, gibbs18Energy (fun i => c*gibbs18Lin A z i+d i) A ∂gaussianSpace m := by
  apply gibbs18_master
  · exact continuous_pi fun i => (continuous_const.mul (gibbs18_lin A i)).add continuous_const
  intro z l i
  exact ((gibbs18_coord A z l i).const_mul c).add_const (d i)

end Selection
