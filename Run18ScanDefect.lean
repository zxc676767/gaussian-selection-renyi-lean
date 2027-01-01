import Run18ScanLaw
import Run18RayLaw

/-! A strict gap at a single law is detected on a whole open
interval of leader masses. The winning value is the upper profile. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def scan18Gap (n : ℕ) [NeZero n] (a z : ℝ) :=
  orbit11Answer true n a (entropy a (scan18Law n z)) - gaussianWidth (scan18Law n z)

def scan18Fail (n : ℕ) [NeZero n] (a : ℝ) :=
  {z ∈ scan18Interval n | 0 < scan18Gap n a z}

variable {n : ℕ} [NeZero n] {a z : ℝ}

theorem scan18_nonneg (hn : 1 < n) (ha : 1 < a) (hz : z ∈ scan18Interval n) :
    0 ≤ scan18Gap n a z :=
  sub_nonneg.mpr (orbit11_max_bound ha (scan18_mass hn hz).1 rfl)

theorem scan18_gap (hn : 1 < n) (ha : 1 < a) (hz : z ∈ scan18Interval n) :
    scan18Gap n a z = 0 ↔
    Orbit11Opt true a (entropy a (scan18Law n z)) (scan18Law n z) := by
  have hp := (scan18_mass hn hz).1
  rw [scan18Gap,sub_eq_zero,Orbit11Opt,if_pos rfl,orbit11_max_test ha hp rfl,
    and_iff_right hp,and_iff_right rfl]
  exact eq_comm

theorem scan18_open (hn : 1 < n) (ha : 1 < a) : IsOpen (scan18Fail n a) := by
  have hl : MapsTo (scan18Law n) (scan18Interval n) {p | Law p} :=
    fun _ hz => (scan18_mass hn hz).1
  have he := (entropy_continuousOn n ha).comp (scan18_cont n).continuousOn hl
  have hw := (gaussianWidth_continuous n).comp (scan18_cont n).continuousOn hl
  have hh : MapsTo (entropy a ∘ scan18Law n) (scan18Interval n) (Icc 0 (log n)) :=
    fun _ hz => ⟨entropy_nonneg (hl hz) ha,entropy_le_log (hl hz) ha⟩
  have hg : ContinuousOn (scan18Gap n a) (scan18Interval n) :=
    ((orbit12_continuous n true ha).1.comp he hh).sub hw
  have ho : IsOpen (scan18Interval n) := isOpen_Ioo
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,h⟩
  exact inter_mem (ho.mem_nhds hz) ((hg.continuousAt (ho.mem_nhds hz)).eventually
    (lt_mem_nhds h))

end Selection
