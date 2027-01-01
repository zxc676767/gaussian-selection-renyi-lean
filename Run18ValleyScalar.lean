import Run18ValleyGate
import Run18ValleyBlock
import Run18ValleyIntegral

/-! At each integer index a single number suffices. Its formula
involves integrals and real comparisons of bounded depth. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def valley18Quota (n : ℕ) : ℝ := min (valley18Gate n) (valley18Barrier n) - 1

variable {n : ℕ} {t : ℝ}

theorem valley18_diagram (hn : 2 ≤ n) (ht : t ≤ 1) :
    t ≤ valley18Quota n ↔ Anchor18Diagram n (1+t) := by
  have hc : 1+t ≤ 2 := by linarith
  rw [valley18Quota,le_sub_iff_add_le,add_comm t,le_min_iff,valley18_gate hn hc,
    valley18_barrier hn hc,Anchor18Diagram,and_assoc]

theorem valley18_upper : valley18Quota 2 ≤ 7/17 := by
  have hb : Valley18Block 2 := Or.inl rfl
  have hu := min_le_right (valley18Gate 2) (valley18Barrier 2)
  rw [valley18Quota]
  have hh := (valley18_top (le_refl 2)).2
  have he : valley18Barrier 2 = 1+envelope18Peak 2 := by
    rw [valley18Barrier,if_pos hb,(valley18_top (le_refl 2)).1]
  linarith only [he,hh,hu]

theorem valley18_condition (ht : 0 ≤ t) :
    t ≤ terminal18B ↔ ∀ n ≥ 2, t ≤ valley18Quota n := by
  constructor
  · intro hu n hn
    have hc := anchor18_upper (le_refl 2) (Or.inl rfl)
    have ht' : t ≤ 1 := by linarith only [hu,hc,(valley18_top (le_refl 2)).2]
    exact (valley18_diagram hn ht').mpr ((anchor18_uniform ht).mp hu n hn)
  intro h
  have hu : t ≤ 1 := by linarith only [h 2 le_rfl,valley18_upper]
  exact (anchor18_uniform ht).mpr (fun n hn => (valley18_diagram hn hu).mp (h n hn))

end Selection
