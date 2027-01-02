import Run18TraceCrossSlope
import Run18TraceCrossValue

/-! If the two normalized entropies coalesce at the predicted tie, the centered gap is eventually strictly increasing across the two inputs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_strict (hn : 0 < n) (hl : n < l) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 (rung18Cut n l)))
    (hg : Tendsto (fun i => centerlaw18M (b i) (g i)) F (𝓝 (rung18Cut n l)))
    (hh : ∀ᶠ i in F, f i < g i) :
    ∀ᶠ i in F, trcross18Gap n l (b i) (f i) < trcross18Gap n l (b i) (g i) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero l := ⟨(hn.trans hl).ne'⟩
  have hs := (trcross18_slope n l hb hf hg hh).eventually (lt_mem_nhds (trcross18_pos hn hl))
  filter_upwards [hs,hh,centerlaw18_d_pos hb,(tendsto_nhdsWithin_iff.mp hb).2] with i hi ht hd hu
  have hm := sub_pos.mpr (centerlaw18_mono hu hd ht)
  change 0 < trchart18S n (b i) (f i) (g i) - trchart18S l (b i) (f i) (g i) at hi
  rw [trchart18S,trchart18S,←sub_div,lt_div_iff₀ hm,zero_mul] at hi
  unfold trcross18Gap
  linarith only [hi]

end Selection
