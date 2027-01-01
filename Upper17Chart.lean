import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology
namespace Selection

abbrev Upper17Plane := ℝ × ℝ

theorem upper17_bijective (L : Upper17Plane →L[ℝ] ℝ) (hd : L (0,1) ≠ 0) :
    ∃ e : Upper17Plane ≃L[ℝ] Upper17Plane,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L = (e : Upper17Plane →L[ℝ] Upper17Plane) := by
  let F := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  have hinj : Function.Injective F := by
    intro x y h
    have h₁ : x.1 = y.1 := by
      have h' := congrArg Prod.fst h
      exact h'
    have h₂ : L x = L y := by
      have h' := congrArg Prod.snd h
      exact h'
    have he : x-y = (x.2-y.2) • ((0,1) : ℝ × ℝ) := by ext <;> simp [h₁]
    have hz : L (x-y) = 0 := by rw [map_sub,h₂,sub_self]
    rw [he,map_smul,smul_eq_mul] at hz
    exact Prod.ext h₁ (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hd))
  have hs : Function.Surjective F := LinearMap.injective_iff_surjective.mp
    (show Function.Injective F.toLinearMap from hinj)
  exact ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

/-- A local analytic parameterization of a regular level, including the
identification of every nearby point on that level. -/
theorem upper17_chart {P : Upper17Plane → ℝ} {z : Upper17Plane}
    (hp : AnalyticAt ℝ P z) (hd : fderiv ℝ P z (0,1) ≠ 0) :
    ∃ g : ℝ → Upper17Plane, AnalyticAt ℝ g z.1 ∧ g z.1 = z ∧
      (∀ᶠ u in 𝓝 z.1, (g u).1 = u ∧ P (g u) = P z) ∧
      (∀ᶠ y in 𝓝 z, P y = P z → g y.1 = y) := by
  obtain ⟨e,he⟩ := upper17_bijective _ hd
  let F := fun p : Upper17Plane => (p.1,P p)
  have hF : HasStrictFDerivAt F (e : Upper17Plane →L[ℝ] Upper17Plane) z := by
    rw [←he]
    exact hasStrictFDerivAt_fst.prod hp.hasStrictFDerivAt
  let f := hF.toPartialHomeomorph F
  have hz : z ∈ f.source := hF.mem_toPartialHomeomorph_source
  have hf : AnalyticAt ℝ F z := analyticAt_fst.prod hp
  have hi : AnalyticAt ℝ f.symm (F z) :=
    f.analyticAt_symm' hz hf hF.hasFDerivAt.fderiv
  let j := fun u : ℝ => (u,P z)
  have hj : AnalyticAt ℝ j z.1 := analyticAt_id.prod analyticAt_const
  refine ⟨f.symm ∘ j,hi.comp (f := j) (x := z.1) hj,f.left_inv hz,?_,?_⟩
  · have hT : f.target ∈ 𝓝 (j z.1) := f.open_target.mem_nhds (f.map_source hz)
    filter_upwards [hj.continuousAt hT] with u hu
    have h : F (f.symm (j u)) = j u := f.right_inv hu
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  filter_upwards [f.open_source.mem_nhds hz] with y hy h
  have he' : j y.1 = f y := by change (y.1,P z) = (y.1,P y); rw [h]
  rw [Function.comp_apply,he',f.left_inv hy]

end Selection