import Run18TraceCrossValue

/-! A weak sign at a moving input forces the limiting mass to lie on the corresponding side of the pairwise crossing. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_locate [F.NeBot] (hn : 0 < n) (hl : n < l) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ((∀ᶠ i in F, 0 ≤ trcross18Gap n l (b i) (f i)) → rung18Cut n l ≤ m) ∧
    ((∀ᶠ i in F, trcross18Gap n l (b i) (f i) ≤ 0) → m ≤ rung18Cut n l) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero l := ⟨(hn.trans hl).ne'⟩
  have hc := rung18_positive hn (hn.trans hl)
  have hh := mul_pos (trcross18_pos hn hl) hp
  have ht := trcross18_gap n l hp hb hf
  constructor
  · intro hs
    have h := ge_of_tendsto ht hs
    exact (Real.log_le_log_iff hc hp).mp
      (sub_nonneg.mp (nonneg_of_mul_nonneg_right h hh))
  intro hs
  have h := le_of_tendsto ht hs
  exact (Real.log_le_log_iff hp hc).mp
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right h hh))

end Selection
