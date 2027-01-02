import Run18SplitGainEdges
import Run18SplitGainMass

/-! A single zero of the gain for any real c ≥ 1. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

theorem splitgain18_exists (hc : 1 ≤ c) : ∃! t : ℝ, √c ≤ t ∧ splitgain18D c t = 0 := by
  have hh : ∃ t : ℝ, √c ≤ t ∧ splitgain18D c t = 0 := by
    rcases hc.eq_or_lt with he|h
    · subst c
      exact ⟨1,(sqrt_one).le,splitgain18_one le_rfl⟩
    have hp := zero_lt_one.trans h
    have hl : √c < c := (sqrt_lt hp.le hp.le).mpr (by nlinarith only [h])
    have ha : ContinuousOn (splitgain18D c) (Icc √c c) :=
      (splitgain18_cont hc).mono (fun _ hx => (splitgain18_sqrt hc).trans hx.1)
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hl.le ha
      (show (0:ℝ) ∈ Icc (splitgain18D c √c) (splitgain18D c c) from
        ⟨(splitgain18_lower h).le,(splitgain18_higher h).le⟩)
    exact ⟨t,ht.1,ht'⟩
  obtain ⟨t,ht,ht'⟩ := hh
  exact ⟨t,⟨ht,ht'⟩,fun u hu => (splitgain18_rise hc).injOn hu.1 ht (hu.2.trans ht'.symm)⟩

open Classical in
def splitgain18T (c : ℝ) : ℝ :=
  if h : 1 ≤ c then Classical.choose (splitgain18_exists h).exists else 0

def splitgain18Threshold (c : ℝ) := splitgain18M c (splitgain18T c)

theorem splitgain18_root (hc : 1 ≤ c) :
    √c ≤ splitgain18T c ∧ splitgain18D c (splitgain18T c) = 0 := by
  rw [splitgain18T,dif_pos hc]
  exact Classical.choose_spec (splitgain18_exists hc).exists

end Selection
