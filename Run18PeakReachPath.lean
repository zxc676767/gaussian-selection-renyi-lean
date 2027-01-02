import Run18PeakReachStep

/-! Fit arbitrary vanishing positive increments. There is no lower threshold on their size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}
variable {w d : ℝ} {W X Y : ι → ℝ}

theorem peakreach18_path (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hx : Tendsto X F (𝓝 t))
    (hd : Tendsto g F (𝓝 0)) (hp : ∀ᶠ k in F, 0 < g k) :
    ∃ Y : ι → ℝ, Tendsto Y F (𝓝 t) ∧ ∀ᶠ k in F, X k < Y k ∧
      peakch18C (b k) (W k) (Y k) - peakch18C (b k) (W k) (X k) = g k := by
  have hs := hd.sqrt
  rw [Real.sqrt_zero] at hs
  have hy := hx.add hs
  rw [add_zero] at hy
  have he : ∀ᶠ k in F, X k < X k + √(g k) :=
    hp.mono fun _ h => lt_add_of_pos_right _ (Real.sqrt_pos.mpr h)
  have hl := peakch18_slope ht hb hw hx hy he
  let T (k : ι) (z : ℝ) := z ∈ Ioc (X k) (X k + √(g k)) ∧
    peakch18C (b k) (W k) z - peakch18C (b k) (W k) (X k) = g k
  let Y k := Classical.epsilon (T k)
  have hY : ∀ᶠ k in F, T k (Y k) := by
    have hm := half_pos centerlaw18_pos
    filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hp,peakch18_interval ht hb hw hx hy,
      hs.eventually (gt_mem_nhds hm),hl.eventually (lt_mem_nhds (half_lt_self centerlaw18_pos))]
      with k hu hk hh h1 h2
    exact Classical.epsilon_spec (peakreach18_step hu hk hh (lt_trans h1 h2))
  refine ⟨Y,?_,hY.mono fun _ H => ⟨H.1.1,H.2⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hy (hY.mono fun _ h => h.1.1.le)
    (hY.mono fun _ h => h.1.2)

end Selection
