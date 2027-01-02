import Run18TraceShannon

/-! The positive part of the Shannon boundary law with j leading ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def continuity18A (j : ℕ) (u : ℝ) := (1-u)/j
def continuity18B (j : ℕ) (u : ℝ) := j*negMulLog (continuity18A j u) + negMulLog u
def continuity18R (j : ℕ) : ℝ := 1/((j:ℝ)+1)

variable {j : ℕ} {u : ℝ}

theorem continuity18_cont (j : ℕ) : Continuous (continuity18B j) := by
  exact (continuous_const.mul (continuous_negMulLog.comp
    ((continuous_const.sub continuous_id).div_const (j:ℝ)))).add continuous_negMulLog

theorem continuity18_head (hj : 0 < j) (hu : u < continuity18R j) :
    u < continuity18A j u := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  apply (lt_div_iff₀ hj').mpr
  have h := (lt_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp hu
  linarith only [h]

theorem continuity18_deriv (hj : 0 < j) (hu : u ∈ Ioo (0:ℝ) (continuity18R j)) :
    deriv (continuity18B j) u = log (continuity18A j u) - log u := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have ha := hu.1.trans (continuity18_head hj hu.2)
  have hd : HasDerivAt (continuity18A j) ((0-1)/(j:ℝ)) u :=
    ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).div_const _
  have he := (((hasDerivAt_negMulLog ha.ne').comp u hd).const_mul (j:ℝ)).add
    (hasDerivAt_negMulLog hu.1.ne')
  refine he.deriv.trans ?_
  field_simp
  ring

theorem continuity18_mono (hj : 0 < j) :
    StrictMonoOn (continuity18B j) (Icc 0 (continuity18R j)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuity18_cont j).continuousOn
  rw [interior_Icc]
  intro v hv
  rw [continuity18_deriv hj hv]
  exact sub_pos.mpr (Real.log_lt_log hv.1 (continuity18_head hj hv.2))

end Selection
