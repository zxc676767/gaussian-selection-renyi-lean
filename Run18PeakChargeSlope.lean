import Run18PeakChargeBase

/-! Convergence of charge slopes with no condition on the rate of coalescence of the moving endpoints. -/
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

theorem peakch18_limit (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hx : Tendsto X F (𝓝 t)) :
    Tendsto (fun k => peakch18G (b k) (W k) (X k)) F (𝓝 centerlaw18L) := by
  have hl : Tendsto (fun k => W k - centerlaw18R (b k)*X k) F (𝓝 1) := by
    simpa only [zero_mul,sub_zero] using hw.sub ((centerlaw18_zero hb).mul hx)
  have ha := hl.rpow (tendsto_nhdsWithin_iff.mp hb).1 (Or.inl one_ne_zero)
  rw [Real.rpow_zero] at ha
  exact ha.sub (tracech18_follower_limit ht hb hx)

theorem peakch18_interval (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t)) :
    ∀ᶠ k in F, ∀ z ∈ Icc (X k) (Y k), 0 < z ∧ centerlaw18R (b k)*z < W k := by
  have hl := (centerlaw18_zero hb).mul hy
  rw [zero_mul] at hl
  filter_upwards [hx.eventually (lt_mem_nhds ht),
    hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hw.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with k hh ha hc
  have hk : centerlaw18R (b k)*Y k < W k := lt_trans ha hc
  exact fun z hz => ⟨lt_of_lt_of_le hh hz.1,
    (mul_le_mul_of_nonneg_left hz.2 (centerlaw18_radius _).le).trans_lt hk⟩

theorem peakch18_slope (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t))
    (he : ∀ᶠ k in F, X k < Y k) :
    Tendsto (fun k => sec18S (peakch18C (b k) (W k)) (X k) (Y k)) F (𝓝 centerlaw18L) := by
  refine sec18_smooth (R:=fun k => peakch18G (b k) (W k)) hx hy he ?_
    (fun _ hz => peakch18_limit ht hb hw hz)
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,peakch18_interval ht hb hw hx hy] with k hu hk
  exact fun z hz => peakch18_d hu (hk z hz).1 (hk z hz).2

end Selection
