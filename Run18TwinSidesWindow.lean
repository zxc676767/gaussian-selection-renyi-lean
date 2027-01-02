import Run18TwinCellsBasic

/-! A punctured entropy neighborhood avoids the finite exceptional set, including at a tie or support threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}
variable [NeZero n]

def twinsides18R (n : ℕ) (h : ℝ) := min h (log n - h)

omit [NeZero n] in
theorem twinsides18_pos (hh : h ∈ Ioo 0 (log n)) : 0 < twinsides18R n h :=
  lt_min hh.1 (sub_pos.mpr hh.2)

theorem twinsides18_window (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    ∃ d ∈ Ioc (0:ℝ) (twinsides18R n h),
      Ioo (h-d) h ⊆ Ioo 0 (log n) \ twincells18E n α ∧
      Ioo h (h+d) ⊆ Ioo 0 (log n) \ twincells18E n α := by
  have hF : (twincells18E n α \ {h}).Finite := (twincells18_finite ha).diff
  have hn : (twincells18E n α \ {h})ᶜ ∈ 𝓝 h :=
    hF.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (eventually_mem_set.mpr hn)
  let d := min r (twinsides18R n h)
  have hd : 0 < d := lt_min hr (twinsides18_pos hh)
  have hd' : d ≤ r := min_le_left _ _
  have hd'' : d ≤ twinsides18R n h := min_le_right _ _
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd''
  have hx (t : ℝ) (hl : h-d < t) (hu : t < h+d) (hne : t ≠ h) :
      t ∈ Ioo 0 (log n) \ twincells18E n α := by
    refine ⟨⟨by linarith,by linarith⟩,fun ht => ?_⟩
    exact he (y:=t) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith) ⟨ht,hne⟩
  refine ⟨d,⟨hd,hd''⟩,fun t ht => hx t ht.1 (ht.2.trans (by linarith)) ht.2.ne,?_⟩
  exact fun t ht => hx t (lt_trans (by linarith) ht.1) ht.2 ht.1.ne'

end Selection
