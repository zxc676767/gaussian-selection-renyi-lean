import Run18TraceChartRatio
import Run18TraceChartLimit
import Run18TraceChargeResult
import Run18TraceTransferResult

/-! Limiting slope in normalized entropy at every positive limiting mass. No separation between the two entropy inputs is required beyond strict order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trchart18_result (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hg : Tendsto (fun i => centerlaw18M (b i) (g i)) F (𝓝 m))
    (hh : ∀ᶠ i in F, f i < g i) :
    Tendsto (fun i => trchart18S n (b i) (f i) (g i))
      F (𝓝 ((log (m/(n:ℝ)))^2 * tailtay18C)) := by
  have hx := trchart18_limit n hp hb hf
  have hy := trchart18_limit n hp hb hg
  have ht := (centerlaw18_domain hp hb hf).and (centerlaw18_domain hp hb hg)
  have he := ((tendsto_nhdsWithin_iff.mp hb).2.and (ht.and hh))
  have hl : ∀ᶠ i in F, trchart18Y n (b i) (f i) < trchart18Y n (b i) (g i) :=
    he.mono fun _ h => trchart18_increasing n h.1 h.2.1.1.2.1 h.2.1.2.2.1 h.2.2
  have hm : 0 < m/(n:ℝ) := div_pos hp (Nat.cast_pos.mpr (NeZero.pos n))
  have hq := ((centerlaw18_d hb).div ((tendsto_nhdsWithin_iff.mp hb).1.const_add 1)
    (by norm_num)).mul ((trtrans18_result n hm hb hx hy hl).div
      (tracech18_result n hm hb hx hy hl) centerlaw18_pos.ne')
  rw [add_zero,div_one,mul_div_cancel₀ _ centerlaw18_pos.ne'] at hq
  exact hq.congr' (he.mono fun _ h =>
    (trchart18_ratio n h.1 h.2.1.1.2.1 h.2.1.2.2.1 h.2.2).symm)

end Selection
