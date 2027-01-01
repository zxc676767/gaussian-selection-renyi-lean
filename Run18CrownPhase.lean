import Run18CrownLimit
import Run18ScanFail
import Run18RayExact

/-! Both sides of the threshold, uniformly in order, for all
sufficiently large dimensions. No decision is made inside the
shrinking gap between the two tests. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem crown18_phase {L U : ℝ} (hl : L < bin18Lambda) (hu : bin18Lambda < U) :
    ∀ᶠ j : ℕ in atTop, ∀ a : ℝ, 1 < a →
      (barrier18K (j+3)*(a-1) ≤ L → 0 < orbit12Length (scan18Fail (j+3) a)) ∧
      (U ≤ barrier18K (j+3)*(a-1) →
        ∀ h ∈ Ioo 0 (log (↑(j+3) : ℝ)), Peak18Exact (j+3) a h) := by
  filter_upwards [scan18_below hl,crown18_above hu] with j hj ht
  intro a ha
  have hn : 1 < j+3 := by omega
  have hk := barrier18_K_pos hn
  constructor
  · intro hs
    have hm := lt_of_mul_lt_mul_left (hs.trans_lt hj) hk.le
    apply (scan18_test hn ha).mpr
    rw [ray18_iff hn ha]
    exact not_le.mpr (by linarith only [hm])
  intro hs h hh
  have hm := lt_of_mul_lt_mul_left (ht.trans_le hs) hk.le
  exact ray18_exact (by linarith only [hm]) hh

end Selection
