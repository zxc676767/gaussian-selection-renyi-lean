import Run18ThresholdInverse
import Run18ThresholdEscape
import Run18WinningTransfer

/-! The two gap limits follow jointly from the mass limits and the
Gaussian equations, including the case of a uniform limiting face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j n : ℕ} [NeZero n] {p : ℝ → Fin n → ℝ}
  {a y z d x t : ℝ → ℝ} {h u v : ℝ}

theorem threshold18_gaps (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (hu : u ∈ Ioc 0 (continuity18R j)) (hu' : continuity18B j u = h)
    (hv : threshold18W j v = u)
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s))
    (he : ∀ᶠ s in 𝓝[>] (1:ℝ), Winning18Data j (n-j-1) (s-1) (a s) (y s) (z s)
      (d s) (x s) (t s)) :
    Tendsto x (𝓝[>] 1) atTop ∧ Tendsto d (𝓝[>] 1) (𝓝 v) := by
  have hc := continuity18_limit hj hn hh hu hu' ho
  have hy : Tendsto y (𝓝[>] 1) (𝓝 u) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hc
  have hz : Tendsto z (𝓝[>] 1) (𝓝 0) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hc
  have hx : Tendsto x (𝓝[>] 1) atTop :=
    threshold18_escape (d := d) j (n-j-1) hz (he.mono fun _ H =>
      ⟨H.gap.le,(H.gap.trans H.farther).le,H.last⟩)
  exact ⟨hx,threshold18_inverse (m := n-j-1) hj hv hx hy (he.mono fun _ H => H.shifted)⟩

theorem threshold18_zero_iff (hj : 0 < j) (hv : threshold18W j v = u) :
    v = 0 ↔ u = continuity18R j := by
  rw [← hv,continuity18R,← threshold18_zero j]
  exact (threshold18_W_strict hj).injective.eq_iff.symm

end Selection
