import Run18TurnInt
import Run18GibbsMaster

/-! Integrability of the two linear observations and the
quadratic form on the product space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m r n : ℕ}

abbrev turn18Space (m r : ℕ) := (Fin m → ℝ) × (Fin r → ℝ)

def turn18Left (r : ℕ) (A : Fin n → Fin m → ℝ) (z : turn18Space m r) :=
  gibbs18Lin A z.1

def turn18Right (m : ℕ) (B : Fin n → Fin r → ℝ) (z : turn18Space m r) :=
  gibbs18Lin B z.2

theorem turn18_left (r : ℕ) (A : Fin n → Fin m → ℝ) (i : Fin n) :
    Integrable (fun z => turn18Left r A z i) ((gaussianSpace m).prod (gaussianSpace r)) := by
  simpa only [mul_one,turn18Left] using (gibbs18_int A i).prod_mul
    (integrable_const (μ := gaussianSpace r) (1:ℝ))

theorem turn18_right (m : ℕ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    Integrable (fun z => turn18Right m B z i) ((gaussianSpace m).prod (gaussianSpace r)) := by
  simpa only [one_mul,turn18Right] using (integrable_const (μ := gaussianSpace m)
    (1:ℝ)).prod_mul (gibbs18_int B i)

theorem turn18_cont (A : Fin n → Fin m → ℝ) (B : Fin n → Fin r → ℝ) (d : Fin n → ℝ) (t : ℝ) :
    Continuous (turn18Path (turn18Left r A) (turn18Right m B) d t) :=
  continuous_pi fun i => ((continuous_const.mul ((gibbs18_lin A i).comp continuous_fst)).add
    (continuous_const.mul ((gibbs18_lin B i).comp continuous_snd))).add continuous_const

theorem turn18_E [NeZero n] {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Fin n → Fin m → ℝ) {X : Ω → Fin n → ℝ} (hx : Continuous X) :
    Integrable (fun z => gibbs18Energy (X z) A) μ := by
  have h (l : Fin m) (i : Fin n) :
      Integrable (fun z => gibbs18H (X z) (fun j => A j l) i) μ :=
    stein18_int ((gibbs18_H (fun j => A j l) i).comp hx) (fun z => gibbs18_bdd (X z) (fun j => A j l) i)
  exact integrable_finset_sum _ (fun l _ => integrable_finset_sum _
    (fun i _ => (h l i).mul_const (A i l)))

end Selection
