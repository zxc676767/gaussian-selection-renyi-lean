import Run18AngleTraceRow
import Run18RootMomentPower

/-! All signed powers of the objective are available from integral tests with a lower endpoint fixed by the inputs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open MeasureTheory
variable {g : ℝ → ℝ}

def angletrace18Moment (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) :=
  if l = 0 then g (orbit11Track k l m α h (1/2)) else angletrace18T k l m α h g

theorem angletrace18_moment (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hg : ContDiff ℝ 1 g) :
    angletrace18Moment k l m α h g = rootmoment18 k l m α h g := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [angletrace18Moment,rootmoment18]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  rw [angletrace18Moment,if_neg hl.ne',rootmoment18_row ha hs]
  exact (angletrace18_row ha hr hs.2.1 hl hm lo hi hg).2

theorem angletrace18_result (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) (j : ℕ) :
    angletrace18Moment k l m α h (fun w => (orbit11Signed upper w)^j) =
      ∑ u ∈ rootdirect18Row k l m α h, (orbit11Signed upper (orbit11Track k l m α h u))^j := by
  have hd : ContDiff ℝ 1 (fun x => (orbit11Signed upper x)^j) := by
    have hid : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
    cases upper
    · simp only [orbit11Signed,Bool.false_eq_true,if_false]
      exact hid.neg.pow j
    simp only [orbit11Signed,if_true]
    exact hid.pow j
  rw [angletrace18_moment ha hs hd,rootmoment18_power ha hs]

end Selection
