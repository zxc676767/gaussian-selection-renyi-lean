import Run18BridgeBound

/-! Optimization over observation models and selectors with fixed masses.
A scaled independent Gaussian model realizes the bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {D v : ℝ} {p : Fin n → ℝ}

def Bridge18Feasible {n : ℕ} (D : ℝ) (p : Fin n → ℝ) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (G : Fin n → Ω → ℝ) (m : ℕ) (A : Fin n → Fin m → ℝ) (I : Ω → Fin n),
    Bridge18Law μ G A ∧ Bridge18Diameter μ G D ∧ Measurable I ∧
    pickMass μ I = p ∧ reward μ G I = v

omit [NeZero n] in
theorem bridge18_law (hv : Bridge18Feasible D p v) : Law p := by
  obtain ⟨Ω,inst,μ,hμ,G,m,A,I,_,_,hi,rfl,_⟩ := hv
  exact ⟨pickMass_nonneg μ I, pickMass_sum μ hi⟩

theorem bridge18_le (hd : 0 < D) (hv : Bridge18Feasible D p v) :
    v ≤ bridge18Scale D * gaussianWidth p := by
  obtain ⟨Ω,inst,μ,hμ,G,m,A,I,hl,he,hi,rfl,rfl⟩ := hv
  exact bridge18_bound hd hl he hi

theorem bridge18_realize (D : ℝ) (hp : Law p) :
    Bridge18Feasible D p (bridge18Scale D * gaussianWidth p) := by
  let A := bridge18Diag n (bridge18Scale D)
  obtain ⟨I,hi,hm,hr⟩ := (gaussianWidth_isGreatest hp).1
  refine ⟨Fin n → ℝ, inferInstance, gaussianSpace n, inferInstance, _, n, A, I,
    bridge18_model A, (bridge18_diameter (bridge18_model A)).mpr ?_, hi, hm, ?_⟩
  · intro i j
    unfold A
    rw [bridge18_inc, bridge18_normalize]
    split_ifs
    · exact sq_nonneg _
    exact le_rfl
  · rw [← hr]
    unfold reward A
    simp only [bridge18_diag, integral_mul_left]

theorem bridge18_sharp (hd : 0 < D) (hp : Law p) :
    IsGreatest {v | Bridge18Feasible D p v} (bridge18Scale D * gaussianWidth p) :=
  ⟨bridge18_realize D hp, fun _ hv => bridge18_le hd hv⟩

end Selection
