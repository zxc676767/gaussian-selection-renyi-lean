import Run18TinyCutResult

/-! A minimizer fitting a prescribed support cutoff must obey the finite table in that cutoff, even in arbitrarily large dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintable18_restrict {d r : ℕ} (hd : 0 < d) (hn : 0 < n) (hu : 0 < u)
    (hh : h ∈ Ioo 0 (log 2)) (he : h < rateuniversal18H r u)
    (ht : ∀ l : ℕ, 0 < l → l ≤ d → ordouter18Law l 1 u (ratewindow18H l u))
    (ho : Orbit11Opt false (1+u) h p) (hc : (positiveSupport p).card ≤ d+1) :
    (positiveSupport p).card ≤ r+2 := by
  have hl := lt_min hn hd
  have H := ht _ hl (min_le_right n d)
  have hx : (2:ℝ) ≤ ↑(min n d+1:ℕ) := by exact_mod_cast (show 2 ≤ min n d+1 by omega)
  have hh' := hh.2.trans_le (Real.log_le_log (by norm_num) hx)
  have hv := H.2.2 h ⟨hh.1,hh'⟩
  have hs : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  have hm := (ratetransfer18_down hu (min_le_left n d)
    (show (positiveSupport p).card ≤ min n d+1 by omega) ⟨p,ho,rfl⟩).1
  rw [trsupp18_explicit hv] at hm
  exact tinycut18_cap H.1 he hm

end Selection
