import Run18TwinCellsBasic
import Run18TwinOpenResult

/-! Off the exceptional set every connected interval has a single constant minimizing support size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}
variable [NeZero n]

theorem twincells18_local (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : h ∉ twincells18E n α) :
    ∀ᶠ t in 𝓝 h, Orbit11Supports false n α t = {twincells18J n α h} := by
  have hc : TwinOpen18Cell n h := by
    intro i hi e
    apply he
    exact Or.inr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),e.symm⟩
  exact twinopen18_result ha hh.1 hc (twincells18_mem ha (Ioo_subset_Icc_self hh))
    (fun H => he (Or.inl ⟨hh.1,H⟩))

theorem twincells18_cont (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : h ∉ twincells18E n α) : ContinuousAt (twincells18J n α) h := by
  apply tendsto_const_nhds.congr'
  filter_upwards [twincells18_local ha hh he] with t ht
  exact (twincells18_single ht).symm

theorem twincells18_result (ha : 1 < α) {s : Set ℝ} (hs : IsPreconnected s)
    (hd : s ⊆ Ioo 0 (log n) \ twincells18E n α) (hx : x ∈ s) :
    ∀ t ∈ s, Orbit11Supports false n α t = {twincells18J n α x} := by
  have hc : ContinuousOn (twincells18J n α) s := fun _ ht =>
    (twincells18_cont ha (hd ht).1 (hd ht).2).continuousWithinAt
  intro t ht
  rw [hs.constant hc hx ht]
  exact (twincells18_local ha (hd ht).1 (hd ht).2).self_of_nhds

end Selection
