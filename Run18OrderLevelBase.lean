import Run18OrderLevelFixed
import Run18TraceStairWindow

/-! Choose one closed upper endpoint in excess order so that both endpoint classes and denominator positivity hold down to order one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ordlevel18Base (n : ℕ) (t : ℝ) :=
  ∀ u ∈ Ioc 0 t, 0 < centerlaw18D u ∧
    (∀ h, centerlaw18M u h = tailtie18Mid 0 → tailflat18Class n (1+u) h 1) ∧
    ∀ h, centerlaw18M u h = tailtie18Mid (n-1) → tailflat18Class n (1+u) h n

theorem ordlevel18_base (n : ℕ) [NeZero n] : ∃ t > 0, ordlevel18Base n t := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hm := ordlevel18_mid Nat.one_pos (NeZero.pos n)
  have hn := ordlevel18_mid (NeZero.pos n) le_rfl
  have hs := (centerlaw18_d_pos hb).and (hm.and hn)
  obtain ⟨t,ht,hH⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  exact ⟨t,ht,fun _ hu => hH hu⟩

theorem ordlevel18_pos (l : ℕ) : 0 < tailtie18Mid l :=
  trstair18_pos (n:=l) ⟨trstair18_mono (Nat.zero_le l),le_rfl⟩

end Selection
