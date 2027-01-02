import Run18ThresholdGaps
import Run18ThresholdMultiplier
import Run18ThresholdLift

/-! It suffices to compute one limiting log slope. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j n : ℕ} [NeZero n] {p : ℝ → Fin n → ℝ}
  {a y z d x t : ℝ → ℝ} {h u v L : ℝ}

theorem threshold18_A_pos (hj : 0 < j) (hu : u ∈ Ioc 0 (continuity18R j)) :
    0 < continuity18A j u := by
  rcases hu.2.eq_or_lt with h|h
  · rw [h,continuity18_right hj,h.symm]
    exact hu.1
  exact hu.1.trans (continuity18_head hj h)

theorem threshold18_secant (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (hu : u ∈ Ioc 0 (continuity18R j)) (hu' : continuity18B j u = h)
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s))
    (he : ∀ᶠ s in 𝓝[>] (1:ℝ), Winning18Data j (n-j-1) (s-1) (a s) (y s) (z s)
      (d s) (x s) (t s))
    (hd : Tendsto d (𝓝[>] 1) (𝓝 v)) (hL : 0 < L)
    (hs : Tendsto (fun s => (log (a s)-log (y s))/d s) (𝓝[>] 1) (𝓝 L)) :
    Tendsto (fun s => (s-1)*t s) (𝓝[>] 1) (𝓝 L⁻¹) ∧
    Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
      (𝓝 (-(winning18C ((j:ℝ)+1))*(L⁻¹)^2)) := by
  have hc := continuity18_limit hj hn hh hu hu' ho
  have ha : Tendsto a (𝓝[>] 1) (𝓝 (continuity18A j u)) := (continuous_fst.tendsto _).comp hc
  have hy : Tendsto y (𝓝[>] 1) (𝓝 u) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hc
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < s-1 := by
    filter_upwards [self_mem_nhdsWithin] with s h
    exact sub_pos.mpr h
  have ht := threshold18_multiplier (t := t) ha (threshold18_A_pos hj hu) hy hu.1
    continuity18_gap hp hs hL (he.mono fun _ H => ⟨H.gap,H.scale,H.firstPrice⟩)
  exact ⟨ht,(winning18_transfer hj hn hh ho he (inv_pos.mpr hL) ht hd).2.2⟩

end Selection
