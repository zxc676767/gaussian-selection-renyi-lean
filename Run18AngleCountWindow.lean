import Run18AngleCountCeil
import Run18ScaleTableResult

/-! A single integral starting below every root gives both integrability and the exact ceiling, including an empty row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {x y : ℝ} {N j : ℕ}

open MeasureTheory

theorem anglecount18_window (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hx : x ∈ Ico (0:ℝ) 1)
    (hx₀ : x = 0 → log ↑(k+l : ℕ) < h)
    (hsafe : ∀ t, Orbit11Root k l m α h t → x < t) :
    IntervalIntegrable (phasearc18R (scaletable18F k l m α h)) volume x 1 ∧
    ⌈phaserank18C (scaletable18F k l m α h) x⌉₊ = rootdirect18Count k l m α h + 1 := by
  obtain ⟨G,he,_,h₁,hf,hg,hz,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  have hf' : AnalyticOnNhd ℝ G (Icc x 1) := by
    rcases hx.1.eq_or_lt with h₀|hp
    · rw [← h₀]
      exact hg (hx₀ h₀.symm)
    exact fun t ht => hf t ⟨hp.trans_le ht.1,ht.2⟩
  have hz' : rootdepth18Set G x 1 = rootdepth18Set G 0 1 := by
    apply Subset.antisymm (phaserank18_mono G hx.1)
    intro t ht
    have hrt : Orbit11Root k l m α h t := by rwa [hz] at ht
    exact ⟨⟨hsafe t hrt,ht.1.2⟩,ht.2⟩
  have hi' := phasesum18_count hx.2 hf' (hz'.symm ▸ hs)
  rw [phasearc18End,if_pos h₁,sub_neg_eq_add,hz',hn] at hi'
  have he' := phaserow18_kernel (he.trans (scaletable18_f ha hk hm lo hi).symm)
  obtain ⟨hI,hC⟩ := rootmass18_congr hx.2.le
    (he'.mono (Ioo_subset_Ioo hx.1 le_rfl)) hi'
  exact ⟨hI,anglecount18_phase G x hC⟩

end Selection
