import Run18PhaseHalfClosure

/-! An intervening stationary angle for equal-width levels. The endpoints themselves need not be roots. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory
variable {v y : ℝ}

theorem phasehalf18_sign (hc : ContinuousOn F (Ioo u v)) (hz : ∀ t ∈ Ioo u v, F t ≠ 0) :
    (∀ t ∈ Ioo u v, 0 < F t) ∨ (∀ t ∈ Ioo u v, F t < 0) := by
  by_cases hp : ∀ t ∈ Ioo u v, 0 < F t
  · exact Or.inl hp
  push_neg at hp
  obtain ⟨x,hx,he⟩ := hp
  right
  intro y hy
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := isPreconnected_Ioo.intermediate_value hx hy hc
    (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨he,h⟩)
  exact hz t ht ht'

theorem phasehalf18_between (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (huv : u < v)
    (he : orbit11Track k l m α h u = orbit11Track k l m α h v) :
    ∃ t ∈ Ioo u v, Orbit11Root k l m α h t := by
  have hsub := Ioo_subset_Ioo hu.1.le hv.2.le
  have hw := phasewidth18_interior ha hk hl hm lo hi
  by_contra! hn
  have hz (t : ℝ) (ht : t ∈ Ioo u v) : rootdirect18F k l m α h t ≠ 0 := by
    intro e
    have hs : t ∈ rootdepth18Set (rootdirect18F k l m α h) 0 1 := ⟨hsub ht,e⟩
    rw [rootdirect18_set ha hk hl hm lo hi] at hs
    exact hn t ht hs
  have hc := (rootdirect18_cont ha hk hm lo hi).mono hsub
  obtain ⟨hp,hm'⟩ := (phaseorder18_result ha hk hl hm lo hi).1 _ ordConnected_Ioo hsub
  exact phasehalf18_separate huv (hw _ hu).continuousAt (hw _ hv).continuousAt
    ((phasehalf18_sign hc hz).imp hp hm') he

end Selection
