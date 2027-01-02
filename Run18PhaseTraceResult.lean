import Run18PhaseTraceLimit

/-! The genuine uncut improper trace for every C¹ test, on every admissible arc. Its value agrees with the finite stationary sum and with the previously certified fixed-cut calculation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}
variable {g : ℝ → ℝ}

theorem phasetrace18_integrable (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (phasemoment18K k l m α h g) volume x 1 := by
  obtain ⟨y,hy,hI,_⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
    (phasetrace18_tail ha hr hk hl hm lo hi hg)).exists
  apply hI.mono_set
  rw [uIcc_of_le hx.2.le,uIcc_of_le (hy.2.trans hx.2).le]
  exact Icc_subset_Icc hy.2.le le_rfl

theorem phasetrace18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    (∀ x ∈ Ioo (0:ℝ) 1, IntervalIntegrable (phasemoment18K k l m α h g) volume x 1) ∧
    Tendsto (phasetrace18T k l m α h g) (𝓝[>] 0)
      (𝓝 (∑ t ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h t))) ∧
    Tendsto (phasetrace18T k l m α h g) (𝓝[>] 0) (𝓝 (angletrace18T k l m α h g)) := by
  have ht := phasetrace18_limit ha hr hk hl hm lo hi hg
  refine ⟨fun _ hx => phasetrace18_integrable ha hr hk hl hm lo hi hg hx,ht,?_⟩
  rw [(angletrace18_row ha hr hk hl hm lo hi hg).2]
  exact ht

end Selection
