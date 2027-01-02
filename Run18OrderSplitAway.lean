import Run18OrderSplitGap
import Run18OrderMaxOptions
import Tail18Final

/-! Uniformly away from zero entropy the first band already forces the split multiplicities up to and including log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ordsplit18_away (hc : 1 ≤ c) (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h ∈ Ioc 0 (log 2), ε ≤ h →
      ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p → tailsplit18Shape p := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := hb.mul_const (1+log ↑(c+1+1 : ℕ))
  have hg := hb.const_mul 10000
  rw [zero_mul] at hs
  rw [mul_zero] at hg
  filter_upwards [self_mem_nhdsWithin,hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/400)),
    hg.eventually (gt_mem_nhds he)] with u hu hs' hg'
  change 0 < u at hu
  intro h hh hh' p hp
  have ht := ordmax18_domain hc hh
  have hl := ordsplit18_gap hu (Nat.succ_pos (c+1))
  have hs'' : (1+u-1)*(1+log ↑(c+1+1 : ℕ)) ≤ 1/400 := by
    rw [add_sub_cancel_left]
    exact le_of_lt hs'
  have hb' : log ↑(1:ℕ) + tail18Gap (c+1+1) (1+u-1) ≤ h := by
    rw [Nat.cast_one,log_one,zero_add,add_sub_cancel_left]
    exact hl.trans ((le_of_lt hg').trans hh')
  obtain ⟨x,y,z,L,_⟩ := (tail18_bands Nat.one_pos (by omega : 1 < c+1+1)
    (lt_add_of_pos_right _ hu) hs'' hb' (by norm_num; exact hh.2) ht.2).1 (by omega) p hp
  exact ⟨x,y,z,by simpa using L⟩

end Selection
