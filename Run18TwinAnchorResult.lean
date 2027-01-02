import Run18TwinAnchorTail

/-! All ties with a larger right branch are finite away from entropy zero. The merger point is included. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

theorem twinanchor18_result (ha : 1 < α) (hm : 0 < m) (hj : m < j) (hb : 0 < b) :
    {r | b ≤ twinlevel18H 1 m α r ∧ twincompare18D m j α r = 0}.Finite := by
  obtain ⟨a,ha'⟩ := twinanchor18_tail ha hm hj
  obtain ⟨c,hc⟩ := eventually_atTop.1
    ((twinanchor18_zero ha hm).eventually (Iio_mem_nhds hb))
  have hn : ∃ r, twincompare18D m j α r ≠ 0 := ⟨a-1,ha' _ (by linarith)⟩
  apply (twincompare18_result ha hm hj hn a c).subset
  intro r hr
  have hu : r ≤ c := le_of_not_gt fun h => (not_lt.mpr hr.1) (hc r h.le)
  exact ⟨⟨le_of_not_gt (fun h => ha' r h hr.2),hu⟩,hr.2⟩

def twinanchor18T (m j : ℕ) (α b : ℝ) :=
  twinlevel18H 1 m α '' {r | b ≤ twinlevel18H 1 m α r ∧ twincompare18D m j α r = 0}

theorem twinanchor18_finite (ha : 1 < α) (hm : 0 < m) (hj : m < j) (hb : 0 < b) :
    (twinanchor18T m j α b).Finite :=
  (twinanchor18_result ha hm hj hb).image _

end Selection
