import Orbit11ThreeEnd
import Orbit11Two

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {α h u : ℝ}

/-- For each middle order and interior entropy on three labels, the
three-level obstruction is exactly a failure of strict separation
from the better of the two endpoint laws. -/
theorem orbit11_middle_strict (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hh : h ∈ Ioo 0 (log 3)) :
    (¬Orbit11Obstacle α h) ↔ ∀ u ∈ Ioo (0:ℝ) 1,
      orbit11End3 α h < orbit11Track 1 1 1 α h u := by
  rw [orbit11_three_end_iff hl hu,and_iff_right hh]
  simp only [not_exists,not_and,not_le]

theorem orbit11_middle_low (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hh : h ∈ Ioo 0 (log 3)) (he : h ≤ binary10Edge α binary10C)
    (hv : u ∈ Ioo (0:ℝ) 1) :
    orbit11End3 α h < orbit11Track 1 1 1 α h u := by
  refine (orbit11_middle_strict hl hu hh).mp ?_ u hv
  rintro ⟨d,hd,hx⟩
  letI := hd
  exact (orbit11_middle_exception hl hu hx).2.1.not_le he

theorem orbit11_middle_endpoint_test :
    Orbit11TwoOn (Icc 1.1 1.25) ↔
      ∀ α ∈ Icc (1.1:ℝ) 1.25, ∀ h ∈ Ioo (0:ℝ) (log 3),
        binary10Edge α binary10C < h →
        ∀ u ∈ Ioo (0:ℝ) 1, orbit11End3 α h < orbit11Track 1 1 1 α h u := by
  rw [orbit11_two_no_obstacle]
  constructor
  · intro hall α ha h hh _
    exact (orbit11_middle_strict ha.1 ha.2 hh).mp fun ho => hall ⟨α,ha,h,ho⟩
  rintro hall ⟨α,ha,h,ho⟩
  have hh := ((orbit11_three_end_iff ha.1 ha.2).mp ho).1
  have hw : binary10Edge α binary10C < h := by
    obtain ⟨d,hd,hx⟩ := ho
    letI := hd
    exact (orbit11_middle_exception ha.1 ha.2 hx).2.1
  exact (orbit11_middle_strict ha.1 ha.2 hh).mpr (hall α ha h hh hw) ho

end Selection
