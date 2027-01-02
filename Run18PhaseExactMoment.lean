import Run18AngleTraceResult
import Run18PhaseTraceResult

/-! All signed powers of the objective are available from integral tests in the improper limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open MeasureTheory
variable {g : ℝ → ℝ}

def phaseexact18Moment (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) :=
  if l = 0 then g (orbit11Track k l m α h (1/2)) else limUnder (𝓝[>] (0:ℝ)) (phasetrace18T k l m α h g)

theorem phaseexact18_moment (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hg : ContDiff ℝ 1 g) :
    phaseexact18Moment k l m α h g = rootmoment18 k l m α h g := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [phaseexact18Moment,rootmoment18]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  rw [phaseexact18Moment,if_neg hl.ne',rootmoment18_row ha hs]
  exact (phasetrace18_result ha hr hs.2.1 hl hm lo hi hg).2.1.limUnder_eq

theorem phaseexact18_moment_power (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) (j : ℕ) :
    phaseexact18Moment k l m α h (fun w => (orbit11Signed upper w)^j) =
      ∑ u ∈ rootdirect18Row k l m α h, (orbit11Signed upper (orbit11Track k l m α h u))^j := by
  have hd : ContDiff ℝ 1 (fun x => (orbit11Signed upper x)^j) := by
    have hid : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
    cases upper
    · simp only [orbit11Signed,Bool.false_eq_true,if_false]
      exact hid.neg.pow j
    simp only [orbit11Signed,if_true]
    exact hid.pow j
  rw [phaseexact18_moment ha hs hd,rootmoment18_power ha hs]

end Selection
