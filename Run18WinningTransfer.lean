import Run18WinningSystem
import Run18WinningPriced
import Run18ContinuityLeading

/-! Reduction of the exact rate in Proposition 34 to a bounded-gap limit
and a limit for the price multiplier, for arbitrary choices of optimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j n : ℕ} [NeZero n] {p : ℝ → Fin n → ℝ}
  {a y z d x t : ℝ → ℝ} {h c v : ℝ}

theorem winning18_separated (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)) :
    ∀ᶠ s in 𝓝[>] (1:ℝ), (z s)^(s-1) ≤ exp (-(1/25)) := by
  filter_upwards [self_mem_nhdsWithin,ho,continuity18_band hj hn hh] with s hs hu ht
  obtain ⟨_,_,_,hl,hz,_⟩ := ht (p s) hu.1
  obtain ⟨i,hi⟩ := hl.exists_c
  apply winning18_power n (NeZero.pos _) (sub_pos.mpr hs) hu.2.pos
  exact (hu.2.lower i (hl.pos.trans_eq hi.symm)).trans (hi.trans_le hz.le)

theorem winning18_transfer (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s))
    (he : ∀ᶠ s in 𝓝[>] (1:ℝ), Winning18Data j (n-j-1) (s-1) (a s) (y s) (z s)
      (d s) (x s) (t s))
    (hc : 0 < c) (ht : Tendsto (fun s => (s-1)*t s) (𝓝[>] 1) (𝓝 c))
    (hd : Tendsto d (𝓝[>] 1) (𝓝 v)) :
    Tendsto (fun s => (z s)^(s-1)) (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (fun s => (s-1)*x s) (𝓝[>] 1) (𝓝 c) ∧
    Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
      (𝓝 (-(winning18C ((j:ℝ)+1))*c^2)) := by
  obtain ⟨u,⟨hu,hv⟩,_⟩ := continuity18_root hj hh
  have ha : Tendsto a (𝓝[>] 1) (𝓝 (continuity18A j u)) :=
    (continuous_fst.tendsto _).comp (continuity18_limit hj hn hh hu hv ho)
  have hA : 0 < continuity18A j u := by
    rcases hu.2.eq_or_lt with h|h
    · rw [h,continuity18_right hj,h.symm]
      exact hu.1
    exact hu.1.trans (continuity18_head hj h)
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < s-1 := by
    filter_upwards [self_mem_nhdsWithin] with s h
    exact sub_pos.mpr h
  exact winning18_priced j (n-j-1) continuity18_gap hs hc ht ha hA hd
    (he.mono fun _ h => h.gap.le) (he.mono fun _ h => h.last)
    (Real.exp_lt_one_iff.mpr (by norm_num)) (winning18_separated hj hn hh ho)
    (he.mono fun _ h => h.lastPrice)

end Selection
