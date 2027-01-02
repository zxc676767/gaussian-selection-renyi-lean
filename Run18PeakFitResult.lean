import Run18PeakFitRatio
import Run18PeakTransferResult
import Run18PeakReachResult

/-! A feasible higher-entropy comparison whose exact normalized width secant attains the predicted limit, with no constraint on the entropy spacing. -/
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

theorem PeakReach18Data.fit (H : PeakReach18Data P I J b f F m t)
    (hg : Tendsto (fun k => centerlaw18M (b k) (g k)) F (𝓝 m))
    (he : ∀ᶠ k in F, f k < g k) :
    ∃ Q : ι → Fin (n+1) → ℝ, (∀ᶠ k in F, Law (Q k) ∧ entropy (1+b k) (Q k) = g k) ∧
      Tendsto (fun k => peakslope18S (b k) (f k) (g k) (P k) (Q k))
        F (𝓝 ((log t)^2 * tailtay18C)) := by
  obtain ⟨Y,hy,hv⟩ := H.reach hg he
  refine ⟨fun k => peakmove18P (P k) (I k) (J k) (b k) (Y k),hv.mono fun _ h => h.2,?_⟩
  have hs := hv.mono fun _ h => h.1
  have hz := H.transfer H.second hy hs
  have hd := peakch18_result H.pos H.ord H.total H.cap H.frozen H.second hy hs
  have hm := peakch18_slope H.pos H.ord H.total H.second hy hs
  have hq := ((centerlaw18_d H.ord).div ((tendsto_nhdsWithin_iff.mp H.ord).1.const_add 1)
    (by norm_num)).mul ((hz.add hd).div hm centerlaw18_pos.ne')
  rw [add_zero,div_one,add_zero,mul_div_cancel₀ _ centerlaw18_pos.ne'] at hq
  apply hq.congr'
  filter_upwards [hv,H.valid,(tendsto_nhdsWithin_iff.mp H.ord).2] with k h hh hu
  exact (peakfit18_ratio hh.2.2.2 hu hh.1 hh.2.1 h.2.1 h.2.2 h.1).symm

end Selection
