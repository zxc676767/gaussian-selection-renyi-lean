import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.GCongr

noncomputable section
open Complex Metric Set MeasureTheory
namespace Selection

theorem circle12_partial {s : Finset ℂ} (hs : s.Nonempty) {z : ℂ} (hz : z ∉ s) :
    (∑ a ∈ s, Lagrange.nodalWeight s id a * (z-a)⁻¹) =
      (∏ a ∈ s, (z-a))⁻¹ := by
  have hh : Set.InjOn (id : ℂ → ℂ) ↑s := fun _ _ _ _ e => e
  have h := congrArg (Polynomial.eval z) (Lagrange.sum_basis hh hs)
  rw [Polynomial.eval_finset_sum, Polynomial.eval_one] at h
  have h1 : (∏ a ∈ s, (z-a)) * (∑ a ∈ s, Lagrange.nodalWeight s id a * (z-a)⁻¹) = 1 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Lagrange.eval_basis_not_at_node hi (show z ≠ id i from
      fun he => hz ((show z = i from he).symm ▸ hi)), Lagrange.eval_nodal]
    rfl
  exact eq_inv_of_mul_eq_one_right h1

theorem circle12_sum {ι : Type} (s : Finset ι) (g : ι → ℂ → ℂ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ i ∈ s, ContinuousOn (g i) (sphere 0 R)) :
    (∮ z in C((0:ℂ),R), ∑ i ∈ s, g i z) =
    ∑ i ∈ s, (∮ z in C((0:ℂ),R), g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hh : CircleIntegrable (fun _ : ℂ => (0:ℂ)) 0 R :=
      ContinuousOn.circleIntegrable hr continuousOn_const
    simpa using circleIntegral.integral_sub hh hh
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, ContinuousOn (g i) (sphere 0 R) :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hs' : ContinuousOn (fun z => ∑ i ∈ s, g i z) (sphere 0 R) :=
      continuousOn_finset_sum s hs
    simp only [Finset.sum_insert ha]
    have ht : ContinuousOn (fun z => g a z + ∑ i ∈ s, g i z) (sphere 0 R) := ha'.add hs'
    have hq := circleIntegral.integral_sub (ht.circleIntegrable hr) (hs'.circleIntegrable hr)
    simp only [add_sub_cancel_right] at hq
    rw [← ih hs]
    exact sub_eq_iff_eq_add.mp hq.symm

theorem circle12_residues {s : Finset ℂ} (hs : s.Nonempty) {R : ℝ} (hr : 0 < R)
    (ha : ∀ a ∈ s, ‖a‖ < R) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 R)) :
    (∮ z in C((0:ℂ),R), (∏ a ∈ s, (z-a))⁻¹ * f z) =
      (2*(Real.pi:ℂ)*I) * ∑ a ∈ s, Lagrange.nodalWeight s id a * f a := by
  let g := fun (a z : ℂ) => Lagrange.nodalWeight s id a * ((z-a)⁻¹ * f z)
  have h0 : ∀ z ∈ sphere (0:ℂ) R, z ∉ s := by
    intro z hz hzs
    exact (ha z hzs).ne (by simpa [Metric.mem_sphere] using hz)
  have hc : ContinuousOn f (sphere 0 R) := hf.2.mono (by
    rw [closure_ball (0:ℂ) hr.ne']
    exact sphere_subset_closedBall)
  have hg : ∀ a ∈ s, ContinuousOn (g a) (sphere 0 R) := by
    intro a h
    have hne : ∀ z ∈ sphere (0:ℂ) R, z-a ≠ 0 := by
      intro z hz
      exact sub_ne_zero.mpr fun he => h0 z hz (he.symm ▸ h)
    exact continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀ hne).mul hc)
  have he : EqOn (fun z => (∏ a ∈ s, (z-a))⁻¹ * f z)
      (fun z => ∑ a ∈ s, g a z) (sphere 0 R) := by
    intro z hz
    dsimp only [g]
    rw [← circle12_partial hs (h0 z hz), Finset.sum_mul]
    simp only [mul_assoc]
  rw [circleIntegral.integral_congr hr.le he,circle12_sum s g hr.le hg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a h => ?_
  have ht := hf.circleIntegral_sub_inv_smul (show a ∈ ball (0:ℂ) R by
    simpa [Metric.mem_ball] using ha a h)
  simp only [smul_eq_mul] at ht
  unfold g
  rw [circleIntegral.integral_const_mul,ht]
  ring

theorem circle12_residue_bound {s : Finset ℂ} (hs : s.Nonempty)
    {A R M : ℝ} (hr : 0 < R) (har : A < R)
    (ha : ∀ a ∈ s, ‖a‖ ≤ A) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 R))
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ M) :
    ‖∑ a ∈ s, Lagrange.nodalWeight s id a * f a‖ ≤ R * ((R-A)^s.card)⁻¹ * M := by
  have h (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) :
      ‖(∏ a ∈ s, (z-a))⁻¹ * f z‖ ≤ ((R-A)^s.card)⁻¹ * M := by
    have he : ‖z‖ = R := by simpa [mem_sphere] using hz
    rw [norm_mul,norm_inv,norm_prod]
    have hpos : 0 < R-A := sub_pos.mpr har
    refine mul_le_mul ?_ (hb z hz) (norm_nonneg _) (by positivity)
    apply inv_anti₀ (pow_pos hpos _)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hpos.le) (fun a h => by
      linarith only [he, ha a h, norm_sub_norm_le z a])
  have hc := circleIntegral.norm_integral_le_of_norm_le_const hr.le h
  rw [circle12_residues hs hr (fun a h => (ha a h).trans_lt har) hf,
    norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hc
  rw [mul_assoc (2 * Real.pi) R,←mul_assoc R] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

end Selection
