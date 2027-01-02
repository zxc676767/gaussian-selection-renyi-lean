import Run18TwinSpanResult

/-! The statistic is evaluated at the preceding boundary and divided by the length just recovered from the two lag tests. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]
variable {g : ℝ → ℕ → ℕ → ℝ}

def twinmean18I (n : ℕ) (α u : ℝ) :=
  sInf {i : ℕ | 0 < twinlag18T false n i α u}

theorem twinmean18_pick (ha : 1 < α) (hu : u ∈ Ioo 0 (log n)) :
    twinmean18I n α u = twinjump18J false n α u := by
  have he : {i : ℕ | 0 < twinlag18T false n i α u} = {twinjump18J false n α u} := by
    ext i
    exact (twinlag18_result ha hu false i).trans mem_singleton_iff.symm
  rw [twinmean18I,he,csInf_singleton]

def twinmean18F (n : ℕ) (α : ℝ) (g : ℝ → ℕ → ℕ → ℝ) (h : ℝ) :=
  if 0 < twinspan18U n α h ∧ 0 < twinspan18S n α h then
    g (twinspan18U n α h) (twinmean18I n α (twinspan18U n α h)) (twincells18J n α h) /
      twinspan18S n α h
  else 0

theorem twinmean18_point (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α) (g : ℝ → ℕ → ℕ → ℝ) :
    twinmean18F n α g h =
      if 0 < a then g a (twinjump18J false n α a) (twinjump18J true n α a) / (b-a) else 0 := by
  obtain ⟨h₁,h₂⟩ := twinspan18_result ha H hh he
  simp only [twinmean18F,h₁,h₂,sub_pos.mpr H.sep,and_true]
  split
  next hp =>
    have hj := H.left.resolve_left hp.ne'
    rw [twinmean18_pick ha hj.1,← twinjump18_off ha (H.inside hh).1 he true,
      twinedges18_start ha H hh hp]
  rfl

end Selection
