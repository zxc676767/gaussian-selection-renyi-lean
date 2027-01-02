import Run18FaceLimitSlope
import Run18ThresholdInterior

/-! The right edge h = log (j+1) is part of the lower band. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j n : ℕ} [NeZero n] {p : ℝ → Fin n → ℝ}
  {a y z : ℝ → ℝ} {h u v : ℝ}

theorem facelimit18_edge (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (he : h = log ((j:ℝ)+1))
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)) :
    Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
      (𝓝 (-(winning18C ((j:ℝ)+1))*((rankMean (j+1))⁻¹)^2)) := by
  have hu : continuity18R j ∈ Ioc 0 (continuity18R j) :=
    ⟨by unfold continuity18R; positivity,le_rfl⟩
  have hv := (continuity18_edge hj).2.trans he.symm
  obtain ⟨d,x,t,H⟩ := threshold18_lift ho
  obtain ⟨hx,hd⟩ := threshold18_gaps hj hn hh hu hv (threshold18_zero j) ho H
  have hlim := continuity18_limit hj hn hh hu hv ho
  have hy : Tendsto y (𝓝[>] 1) (𝓝 (continuity18R j)) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hs := facelimit18_slope (p := p) (a := a) (z := z) (t := t) hj hd hx hy
    (ho.mono fun _ hl => ⟨hl.1.1,hl.2⟩) H
  exact (threshold18_secant hj hn hh hu hv ho H hd (rankMean_pos (Nat.succ_pos j)) hs).2

def facelimit18C (j : ℕ) (h u v : ℝ) : ℝ :=
  if h = log ((j:ℝ)+1) then (rankMean (j+1))⁻¹ else v/log (continuity18A j u/u)

theorem facelimit18_rate (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (hu : u ∈ Ioc 0 (continuity18R j)) (hu' : continuity18B j u = h)
    (hv : 0 ≤ v) (hv' : threshold18W j v = u)
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)) :
    Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
      (𝓝 (-(winning18C ((j:ℝ)+1))*(facelimit18C j h u v)^2)) := by
  unfold facelimit18C
  split_ifs with he
  · exact facelimit18_edge hj hn hh he ho
  have hr : u ≠ continuity18R j := by
    intro he'
    rw [he',(continuity18_edge hj).2] at hu'
    exact he hu'.symm
  have hp := hv.lt_of_ne (Ne.symm (mt (threshold18_zero_iff hj hv').mp hr))
  exact threshold18_open hj hn hh ⟨hu.1,hu.2.lt_of_ne hr⟩ hu' hp hv' ho

end Selection
