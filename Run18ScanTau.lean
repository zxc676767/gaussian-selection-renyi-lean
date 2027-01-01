import Run18ScanFail
import Run18RayLimit

/-! An exact definite integral for the all-entropy order threshold.
The outer test set is open, even without global regularity in order
of the inner numerical value. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def scan18Orders (n : ℕ) [NeZero n] :=
  {a ∈ Ioo (1:ℝ) 2 | 0 < orbit12Length (scan18Fail n a)}

def scan18Tau (n : ℕ) [NeZero n] := 1 + orbit12Length (scan18Orders n)

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem scan18_order (hn : 1 < n) (ha : 1 < a) :
    0 < orbit12Length (scan18Fail n a) ↔ a < ray18Tau n := by
  rw [scan18_test hn ha,ray18_iff hn ha,not_le]

theorem scan18_orders (hn : 1 < n) : scan18Orders n = Ioo 1 (ray18Tau n) := by
  ext a
  have hu : ray18Tau n < 2 := by linarith only [(ray18_bounds n).2,triad_interval.2]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha.1,(scan18_order hn ha.1).mp h⟩
  intro h
  exact ⟨⟨h.1,h.2.trans hu⟩,(scan18_order hn h.1).mpr h.2⟩

theorem scan18_tau (hn : 1 < n) : scan18Tau n = ray18Tau n := by
  rw [scan18Tau,scan18_orders hn,orbit12_length measurableSet_Ioo,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (ray18_bounds n).1)]
  ring

end Selection
