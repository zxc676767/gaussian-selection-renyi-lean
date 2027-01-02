import Run18PhaseMomentSum
import Run18PhaseWidthResult
import Run18PhaseRowResult

/-! The Gaussian trace on any tail containing all interior zeros, including a regular left endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {g : ℝ → ℝ} {a : ℝ}

theorem phasemoment18_row (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hg : ContDiff ℝ 1 g) (hx : a ∈ Ico (0:ℝ) 1)
    (ha' : a = 0 → log ↑(k+l : ℕ) < h)
    (hc : ∀ t, Orbit11Root k l m α h t → a < t) :
    rootmass18On (phasemoment18Weight (phasechart18F k l m α h) (orbit11Track k l m α h) g) a 1
      ((∑ t ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h t)) +
       (if a = 0 then g (orbit11Track (k+l) 0 m α h (1/2)) / 2
        else g (orbit11Track k l m α h a) * phasearc18Start (phasechart18F k l m α h) a) +
       g (orbit11Track k 0 (l+m) α h (1/2)) / 2) := by
  obtain ⟨G,he,h₀,h₁,hG,hG',hz,_,_⟩ := phaserow18_core ha hr hk hl hm lo hi
  obtain ⟨W,hw,hv,hW,hW'⟩ := phasewidth18_result ha hk hl hm lo hi
  have hs : ∀ t, t ∈ rootdirect18Row k l m α h ↔ t ∈ Ioo a 1 ∧ G t = 0 := by
    intro t
    have heq : t ∈ rootdepth18Set G 0 1 ↔ Orbit11Root k l m α h t := by rw [hz]; rfl
    rw [rootdirect18_triple ha hr hk hl hm lo hi]
    constructor
    · intro h
      exact ⟨⟨hc t h,h.shape.bound⟩,(heq.mpr h).2⟩
    intro h
    exact heq.mp ⟨⟨hx.1.trans_lt h.1.1,h.1.2⟩,h.2⟩
  have han : AnalyticOnNhd ℝ W (Ioo 0 1) := fun t h => hW t ⟨h.1,h.2.le⟩
  have hf := phasemoment18_sum he hw han hg hx
  by_cases hcut : a = 0
  · subst a
    obtain ⟨hw₀,hwa⟩ := hW' (ha' rfl)
    have hm' := hf (hG' (ha' rfl)) hwa h₁ _ hs
    rw [hw₀,hv,phasearc18Start,if_pos h₀] at hm'
    rw [if_pos rfl]
    convert hm' using 1
    ring
  have ht : a ∈ Ioo (0:ℝ) 1 := ⟨hx.1.lt_of_ne (Ne.symm hcut),hx.2⟩
  have sub : Icc a (1:ℝ) ⊆ Ioc 0 1 := fun _ ht' => ⟨ht.1.trans_le ht'.1,ht'.2⟩
  have hm' := hf (fun t h => hG t (sub h)) (fun t h => hW t (sub h)) h₁ _ hs
  have he' : G =ᶠ[𝓝 a] phasechart18F k l m α h := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h'
    exact he h'
  rw [hv,hw ht,phasearc18Start,phasearc18Theta,he'.deriv_eq,he'.eq_of_nhds] at hm'
  rw [if_neg hcut]
  exact hm'

end Selection
