import Run18PeakMoveGap

/-! The comparison on a fixed neighborhood only requires that the leader retain a majority. The smooth reference is the one-follower curve. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}

theorem peakmove18_window (hne : j ≠ i) (hp : Law p) (hu : 0 < u) (hu' : u ≤ 1)
    (hk : 0 < centerlaw18K u) (hx : 0 < x)
    (hr : Icc x y ⊆ tailcurve18Range 1 u)
    (hh : 1/2 ≤ p i + p j - centerlaw18R u * y)
    (hat : a < t) (ha : x ≤ a-trscale18J u) (ht : t+trscale18J u ≤ y) :
    Sec18Window (peakmove18V p i j u) (tailcurve18U 1 u) (trscale18R 1 u)
      (trscale18B x u) a t (trscale18J u) := by
  have hw (z : ℝ) (hz : z ∈ Icc x y) :
      Law (peakmove18P p i j u z) ∧ 0 < peakmove18P p i j u z i := by
    have hl := hh.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hz.2 (centerlaw18_radius u).le) _)
    exact ⟨(peakmove18_leader hne hp (hx.le.trans hz.1) hl).1,by
      rw [peakmove18P,if_pos rfl]
      exact lt_of_lt_of_le (by norm_num) hl⟩
  refine sec18_window
    (B:=fun z => tailcurve18D u * tailcurve18C 1 u z)
    (G:=fun z => tailcurve18D u * tracech18G 1 u z)
    (T:=fun z => tailcurve18D u * tracech18T 1 u z)
    hat (trscale18_pos hk) (Icc_subset_Icc ha ht)
    (peakmove18_concave (fun z hz => (hw z hz).1)) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact mul_nonneg (abs_nonneg _) (by positivity)
  · exact fun _ hz => (tracech18_d hu (hr hz)).const_mul _
  · exact fun _ hz => (tracech18_dd (hr hz)).const_mul _
  · exact fun _ hz => tracech18_scaled hu hu' (hr hz) hx hz.1 _
  · exact fun z hz => peakmove18_above hne (hw z hz).1 (hw z hz).2
  · exact fun _ hz => trscale18_d hu (hr hz)

end Selection
