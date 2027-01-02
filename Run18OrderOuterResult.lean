import Run18OrderOuterBoth
import Run18OrderOuterGlue

/-! For every fixed finite dimension, one ordered list simultaneously describes all minimizing laws and their labeled counts on the entire open entropy interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ordouter18Law (n : ℕ) (ε u : ℝ) (H : Fin (n-1) → ℝ) :=
  StrictMono H ∧ (∀ i : Fin (n-1), tailtie18Witness n (i.val+1) ε u (H i)) ∧
    ∀ h ∈ Ioo 0 (log ↑(n+1 : ℕ)), trstair18Profile n u h H

theorem ordouter18_result (n : ℕ) [NeZero n] (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ H : Fin (n-1) → ℝ, ordouter18Law n ε u H := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have ht := trstair18_uniform n he (K:=trstair18Box (n-1)) isCompact_Icc
    (fun _ hm => trstair18_pos hm)
  filter_upwards [ht,ordouter18_both n,centerlaw18_d_pos hb,
    (tendsto_nhdsWithin_iff.mp hb).2] with u ht' ho hd hu
  obtain ⟨H,hw,hp⟩ := ht'
  exact ⟨H,hw.1,hw.2.1,fun h hh =>
    ordouter18_glue hu hd hw.2.1 (ho h hh) (hp h)⟩

end Selection
