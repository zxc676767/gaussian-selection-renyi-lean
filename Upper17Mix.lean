import Upper17Shift
import Upper17Chart
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def upper17Mix (k l m : ℕ) (a b c : ℝ) : Upper17Space :=
  upper17Shift a ^ k * upper17Shift b ^ l * upper17Shift c ^ m

theorem upper17_mix_apply (k l m : ℕ) (a b c t : ℝ) :
    (upper17Mix k l m a b c t).re =
      gaussianPhi (t+a)^k * gaussianPhi (t+b)^l * gaussianPhi (t+c)^m := by
  simp only [upper17Mix,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.pow_apply,
    upper17_shift_real,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]

theorem upper17_mix_analytic (k l m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {z : E} (ha : AnalyticAt ℝ a z) (hb : AnalyticAt ℝ b z)
    (hc : AnalyticAt ℝ c z) :
    AnalyticAt ℝ (fun u => upper17Mix k l m (a u) (b u) (c u)) z :=
  ((((upper17_shift_analytic _).comp ha).pow k).mul
    (((upper17_shift_analytic _).comp hb).pow l)).mul (((upper17_shift_analytic _).comp hc).pow m)

theorem upper17_rpow {x : ℝ} (hx : 0 < x) (α : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => t^α) x := by
  have hm : (x:ℂ) ∈ Complex.slitPlane := Or.inl hx
  have hf : AnalyticAt ℂ (fun z : ℂ => z ^ (α:ℂ)) (x:ℂ) :=
    analyticAt_id.cpow analyticAt_const hm
  have hg : AnalyticAt ℝ (fun z : ℂ => z ^ (α:ℂ)) (Complex.ofRealCLM x) :=
    hf.restrictScalars
  have hh := (Complex.reCLM.analyticAt _).comp (hg.comp (Complex.ofRealCLM.analyticAt _))
  apply hh.congr
  filter_upwards [lt_mem_nhds hx] with t ht
  change ((t:ℂ)^(α:ℂ)).re = t^α
  rw [←Complex.ofReal_cpow ht.le,Complex.ofReal_re]

end Selection