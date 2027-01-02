import Run18TwinCellsResult
import Orbit12Length

/-! A support can be missing on a set with isolated exceptions. The exact set is Borel. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}

theorem twinmeasure18_measurable {E : Set ℝ} (hf : E.Finite)
    (ho : ∀ x ∈ s, x ∉ E → ∀ᶠ y in 𝓝 x, y ∈ s) : MeasurableSet s := by
  have he : IsOpen (s \ E) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (ho x hx.1 hx.2) (hf.isClosed.isOpen_compl.mem_nhds hx.2)
  have hu : MeasurableSet ((s \ E) ∪ (s ∩ E)) :=
    he.measurableSet.union (hf.subset inter_subset_right).measurableSet
  rwa [show (s \ E) ∪ (s ∩ E) = s by ext; simp] at hu

def twinmeasure18Bad (n i : ℕ) (α : ℝ) :=
  {h ∈ Ioo 0 (log n) | i ∉ Orbit11Supports false n α h}

theorem twinmeasure18_bad [NeZero n] (ha : 1 < α) (i : ℕ) :
    MeasurableSet (twinmeasure18Bad n i α) := by
  apply twinmeasure18_measurable (twincells18_finite (n:=n) ha)
  rintro x ⟨hx,hno⟩ he
  have hg := twincells18_local ha hx he
  rw [hg.self_of_nhds] at hno
  filter_upwards [isOpen_Ioo.mem_nhds hx,hg] with y hy hr
  exact ⟨hy,by rwa [hr]⟩

end Selection
