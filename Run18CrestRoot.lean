import Run18CrestContact
import Run18CrestDiagonal
import Run18CrestInner

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

structure Crest18Root (d u : ℝ) : Prop where
  domain : d ∈ Icc (0:ℝ) (floor18Z/2)
  bounds : u ∈ Icc (floor18Z/2) dagger18Z
  zero : crest18I d u = 0

variable {a b d e u v : ℝ}

theorem crest18_exists (hd : d ∈ Icc (0:ℝ) (floor18Z/2)) :
    ∃ u, Crest18Root d u := by
  have hz := floor18_z_pos
  have ht := dagger18_point.bounds.1
  have hl : crest18I d (floor18Z/2) ≤ 0 := by
    rcases hd.2.eq_or_lt with h|h
    · rw [←h]
      exact crest18_diagonal hd.1 hd.2
    exact (crest18_below hd.1 hd.2 (by linarith only [hd.1,hz])
      (by linarith only [h])).le
  have hh : 0 ≤ crest18I d dagger18Z := le_trans (by positivity) (crest18_cap hd.1)
  obtain ⟨z,hz',he⟩ := intermediate_value_Icc
    (by linarith only [hz,ht] : floor18Z/2 ≤ dagger18Z)
    (crest18_continuous d).continuousOn
    (show (0:ℝ) ∈ Icc (crest18I d (floor18Z/2)) (crest18I d dagger18Z) from ⟨hl,hh⟩)
  exact ⟨z,hd,hz',he⟩

theorem Crest18Root.before (s : Crest18Root d u) (hv : d < v) (hl : v < u) :
    crest18I d v < 0 :=
  crest18_inner s.domain.1 s.domain.1 hv hl
    (crest18_diagonal s.domain.1 s.domain.2) s.zero.le

theorem Crest18Root.after (s : Crest18Root d u) (hv : u < v) :
    0 < crest18I d v := by
  rcases (s.domain.2.trans s.bounds.1).eq_or_lt with h|h
  · exact crest18_above (s.bounds.1.trans_eq h.symm) (h.trans_lt hv)
  by_contra! he
  exact (crest18_inner s.domain.1 s.domain.1 h hv
    (crest18_diagonal s.domain.1 s.domain.2) he).ne s.zero

theorem Crest18Root.unique (s : Crest18Root d u) (t : Crest18Root d v) : u = v :=
  le_antisymm (le_of_not_gt fun h => (t.after h).ne' s.zero)
    (le_of_not_gt fun h => (s.after h).ne' t.zero)

end Selection
