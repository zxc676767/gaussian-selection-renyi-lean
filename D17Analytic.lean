import D17Bound
import D17Clear
import D17Jets

noncomputable section
namespace Selection

def d17Fn (d : Bool) (x y : ℝ) := d17Test x y (d17Order d)

/-- Both endpoint functions have a bounded analytic extension off the
three tie lines, with the singularities removed on the complex side.
No rounding or sign assumption is used here. -/
theorem d17_analytic (d : Bool) : ∃ F, Chart12Extends (d17Fn d) F := by
  apply (d17_jets (d17Order d) mid15_nonzero).chart tube15_cover
    (d17_entries _ mid15_nonzero).numerator
  · exact fun _ hp => d17_bounded d hp
  intro x _ y _ hn
  change disk12HN x y (d17Pack (d17Order d) (x,y)) = _
  rw [d17_trace]
  exact d17_clear _ hn

end Selection