import Mix9Win
import Mathlib.Analysis.Convex.Continuous

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace Selection

def mix9Domain (x : ℝ) (p : ℝ → ℝ) :=
  {z | ∃ t : ℝ, osc9Z x t = z ∧ ∃ u < t, 0 < p u}

theorem mix9_open (x : ℝ) (p : ℝ → ℝ) : IsOpen (mix9Domain x p) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,rfl,u,hu,hp⟩
  have hb := lt_add_one t
  have h := osc9_zmono x
  have hc := (pg9_Z x).1
  filter_upwards [Ioo_mem_nhds (h hu) (h hb)] with z hz
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc (hu.trans hb).le hc.continuousOn
    (show z ∈ Icc (osc9Z x u) (osc9Z x (t+1)) from ⟨hz.1.le,hz.2.le⟩)
  exact ⟨v,hv,u,h.lt_iff_lt.mp (hz.1.trans_eq hv.symm),hp⟩

theorem mix9_incr {x : ℝ} {p f : ℝ → ℝ} (hp : Monotone p)
    (hl : ∀ t, (∃ u < t, 0 < p u) → log (p t) = f (osc9Z x t)) :
    MonotoneOn f (mix9Domain x p) := by
  rintro _ ⟨t,rfl,ht⟩ _ ⟨v,rfl,hv⟩ he
  rw [← hl t ht, ← hl v hv]
  obtain ⟨u,hu,hp'⟩ := ht
  exact Real.log_le_log (hp'.trans_le (hp hu.le)) (hp ((osc9_zmono x).le_iff_le.mp he))

end Selection
