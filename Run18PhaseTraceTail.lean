import Run18PhaseLimitResult
import Run18AngleTraceResult

/-! The weighted integrand is integrable on every positive tail. The trace identity holds on all sufficiently long tails. -/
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

theorem phasetrace18_tail (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), IntervalIntegrable (phasemoment18K k l m α h g) volume x 1 ∧
      (∫ t in x..1, phasemoment18K k l m α h g t) =
        (∑ u ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h u)) +
        g (orbit11Track k l m α h x) * phasearc18Start (phasechart18F k l m α h) x +
        g (orbit11Track k 0 (l+m) α h (1/2))/2 := by
  obtain ⟨δ,hδ,hs⟩ : ∃ δ ∈ Ioo (0:ℝ) 1, ∀ t, Orbit11Root k l m α h t → δ ≤ t := by
    have hf := rootfin18_result (k:=k) (l:=l) (m:=m) ha hr h
    by_cases he : {t | Orbit11Root k l m α h t}.Nonempty
    · obtain ⟨δ,hδ,hq⟩ := hf.isCompact.exists_isMinOn he continuousOn_id
      have hv : Orbit11Root k l m α h δ := hδ
      exact ⟨δ,⟨hv.shape.middle,hv.shape.bound⟩,fun _ ht => hq ht⟩
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,fun t ht => (he ⟨t,ht⟩).elim⟩
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with x hx
  obtain ⟨hint,he⟩ := phasemoment18_row ha hr hk hl hm lo hi hg
    ⟨hx.1.le,hx.2.trans hδ.2⟩ (fun e => (hx.1.ne' e).elim)
      (fun t ht => hx.2.trans_le (hs t ht))
  rw [if_neg hx.1.ne'] at he
  exact ⟨hint,he⟩

end Selection
